"""Baixa as normas de `data/corpus/selecao.txt` e escreve `data/corpus/corpus.json`.

Para cada norma: URL do índice oficial (ou padrão `leis/lNNNN.htm`), confere no próprio texto o tipo e o
número do ato, segue o link "Texto compilado" quando existe e fica com a versão cuja alteração anotada é
a mais recente (a compilada às vezes está defasada). Snapshots já registrados no manifesto não são
baixados de novo: use `01_parse_planalto.py --refresh-codes CODIGO` para atualizar uma norma específica.
"""

import hashlib
import html as html_lib
import json
import re
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from pathlib import Path
from urllib.parse import urljoin

import requests

B = "https://www.planalto.gov.br/ccivil_03/"
H = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/124.0 Safari/537.36"}
RAW, CORPUS, MANIFEST = Path("data/raw_html"), Path("data/corpus"), Path("data/raw_manifest.json")
NOME = {"LEI": r"Lei", "LC": r"Lei\s+Complementar", "DEL": r"Decreto-?\s*Lei", "DEC": r"Decreto", "MP": r"Medida\s+Provis[óo]ria",
        "EC": r"Emenda\s+Constitucional"}


def ler(raw: bytes) -> str:
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("windows-1252", errors="replace")


def texto(raw: bytes) -> str:
    return re.sub(r"\s+", " ", html_lib.unescape(re.sub(r"(?s)<[^>]+>", " ", ler(raw))))


def ultima_alteracao(t: str) -> tuple:
    anos = [int(a) for a in re.findall(r"(?:Redação dada|Incluíd[oa]|Revogad[oa]|Vide|Acrescid[oa])[^()]{0,80}?de\s+(\d{4})\s*\)", t, re.I)]
    return (max(anos), len(anos)) if anos else (0, 0)


def get(u):
    for _ in range(3):
        try:
            r = requests.get(u, headers=H, timeout=40)
            if r.status_code == 200:
                return r.content
            if r.status_code == 404:
                return None
        except requests.RequestException:
            pass
    return None


def confere(cod: str, t: str) -> bool:
    tipo, num = re.match(r"([A-Z]+)(\d+)", cod).groups()
    n = r"\.?".join([num[:-3], num[-3:]]) if len(num) > 3 else num
    return bool(re.search(NOME[tipo] + r"\s*(?:N\s*[ºo°.]*\s*)?" + n + r"\b", t[:6000].replace("\xa0", " "), re.IGNORECASE))


def baixar(item):
    cod, tema, meta = item
    tipo, num = re.match(r"([A-Z]+)([\d-]+)", cod).groups()
    urls = [meta["url"]] if meta and meta.get("url") else []
    if tipo == "LEI":
        urls += [f"{B}leis/l{num}.htm", f"{B}leis/L{num}.htm", f"{B}leis/1989_1994/L{num}.htm", f"{B}leis/1950-1969/L{num}.htm"]
    if tipo == "DEL":
        urls += [f"{B}decreto-lei/del{num.zfill(4)}.htm"]
    for u in urls:
        raw = get(u)
        if raw is None or not confere(cod, texto(raw)):
            continue
        opcoes = [(ultima_alteracao(texto(raw)), 0, u, raw)]
        for h, rot in re.findall(r"""(?is)<a[^>]+href\s*=\s*["']?([^"'\s>]+)[^>]*>(.*?)</a>""", ler(raw)):
            if re.search(r"texto\s+(?:compilado|consolidado|atualizado)", re.sub(r"\s+", " ", re.sub("<[^>]+>", "", rot)), re.I):
                u2 = urljoin(u, html_lib.unescape(h)).split("#")[0]
                raw2 = get(u2)
                if raw2 and confere(cod, texto(raw2)):
                    opcoes.append((ultima_alteracao(texto(raw2)), 1, u2, raw2))
                break
        # Mesmo ano da última alteração: fica a compilada (menos redações riscadas); senão a mais recente.
        opcoes.sort(key=lambda o: (o[0][0], o[1]))
        alt, _, url, raw = opcoes[-1]
        return cod, tema, meta, url, raw, alt[0], [{"url": o[2], "ultima_alteracao": o[0][0]} for o in opcoes]
    return cod, tema, meta, None, None, 0, urls


def main():
    indice = {}
    for a in json.loads((CORPUS / "indice_planalto.json").read_text(encoding="utf-8")):
        if a["codigo"] not in indice or a["ano"] > indice[a["codigo"]]["ano"]:
            indice[a["codigo"]] = a  # numeração reiniciada (DEL 37/1937 e 37/1966): vale a mais recente
    sel = {}
    for linha in (CORPUS / "selecao.txt").read_text(encoding="utf-8").splitlines():
        if linha.strip() and not linha.startswith("#"):
            tema, cods = linha.split(":", 1)
            for c in cods.split():
                sel.setdefault(c, tema)
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    p = CORPUS / "corpus.json"
    corpus = json.loads(p.read_text(encoding="utf-8")) if p.exists() else {}
    fila = [(c, t, indice.get(c)) for c, t in sel.items() if c not in manifest]
    falhas = []
    RAW.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(10) as ex:
        for cod, tema, meta, url, raw, alt, op in ex.map(baixar, fila):
            if raw is None:
                falhas.append(cod)
                continue
            dest = RAW / f"{cod.lower()}.html"
            dest.write_bytes(raw)
            manifest[cod] = {"url": url, "file": dest.as_posix(), "sha256": hashlib.sha256(raw).hexdigest(),
                             "bytes": len(raw), "retrieved": date.today().isoformat()}
            corpus[cod] = {"tema": tema, "url": url, "ano": meta["ano"] if meta else None,
                           "ementa": meta["ementa"] if meta else None, "ultima_alteracao": alt, "versoes": op}
    for c, t in sel.items():
        if c in corpus:
            corpus[c]["tema"] = t
    p.write_text(json.dumps(corpus, ensure_ascii=False, indent=1, sort_keys=True), encoding="utf-8")
    MANIFEST.write_text(json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{len(fila)} na fila, {len(falhas)} falhas: {falhas}; corpus com {len(corpus)} normas novas")


if __name__ == "__main__":
    main()
