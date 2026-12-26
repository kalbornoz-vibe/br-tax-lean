"""Descobre a legislação tributária federal nos índices oficiais do Planalto.

Percorre os quadros anuais (leis, leis complementares, decretos, decretos-leis, medidas provisórias e
emendas), extrai número, data, ementa e URL de cada ato e marca os de matéria tributária por
palavra-chave na ementa. Saída: `data/corpus/indice_planalto.json` (todos os atos dos quadros) e
`data/corpus/quadros.json` (quadros encontrados, com quantidade de atos, e anos sem quadro).

O índice é o universo; a escolha do que entra no registro fica em `data/corpus/corpus.json`.
"""

import html
import json
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urljoin

import requests

OUT = Path("data/corpus")
B = "https://www.planalto.gov.br/ccivil_03/"
H = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) Chrome/124.0 Safari/537.36"}

TIPOS = [
    ("LC", r"Leis?\s+Complementar(?:es)?"),
    ("DEL", r"Decretos?\s*-?\s*Lei"),
    ("EC", r"Emendas?\s+Constituciona(?:l|is)"),
    ("MP", r"Medidas?\s+Provis[óo]rias?|MPV?"),
    ("LEI", r"Leis?"),
    ("DEC", r"Decretos?"),
]
RE_ATO = re.compile(
    r"^\W*(?:" + "|".join(f"(?P<{k}>{v})" for k, v in TIPOS) + r")?\s*(?:n\s*[ºo°.]*\s*)?(?P<num>\d{1,3}(?:\.\d{3})+|\d+)(?P<suf>-\d+)?"
    r"\s*,?\s*(?:de)?\s*(?P<dia>\d{1,2})\s?[ºo°]?\s*(?:\.|/|\s+de\s+)\s*(?P<mes>\d{1,2}|[a-zç]+)\s*(?:\.|/|\s+de\s+)\s*(?P<ano>\d{4}|\d{2}(?!\d))",
    re.IGNORECASE,
)

RE_TRIB = re.compile(
    r"tribut|impost|contribui(?:ç|c)(?:ão|ões)\s+(?:social|sociais|previdenci|para|de\s+interven|do|dos|ao)|al[íi]quota|"
    r"\bIPI\b|\bIOF\b|\bIRPJ\b|\bIRPF\b|\bIRRF?\b|\bCSLL\b|\bCOFINS\b|\bPIS\b|\bITR\b|\bCIDE\b|Simples\s+Nacional|"
    r"\bfisca(?:l|is)\b|isen(?:ç|c)|imunidade|aduaneir|regime\s+especial|Zona\s+Franca|drawback|cr[ée]dito\s+presumido|"
    r"renda|incentivo|custeio|seguridade|previd[êe]ncia\s+social|\btaxas?\b|parcelamento|d[íi]vida\s+ativa|Receita\s+Federal|"
    r"Fazenda\s+Nacional|exporta(?:ç|c)|importa(?:ç|c)|AFRMM|Marinha\s+Mercante|CONDECINE|lucro|dividend|ganhos?\s+de\s+capital",
    re.IGNORECASE,
)


HUBS = [("LEI", "leis/_Lei-Ordinaria.htm"), ("DEC", "decreto/_Dec_principal.htm"), ("DEC", "decreto/_Dec_ano.htm"),
        ("MP", "mpv/principal.htm"), ("DEL", "decreto-lei/principal_ano.htm")]
RE_QUADRO = re.compile(r"quadro|_leis?\d{4}|_decretos?\d{4}|_mpv?s?\d{4}|leis/quadro/|/_?lei[^/]*\d{4}|/_?dec[^/]*\d{4}", re.IGNORECASE)


def quadros() -> list:
    """URLs dos quadros, tiradas das páginas-índice oficiais, mais os quadros de LC e EC."""
    q = {B + "leis/lcp/quadro_lcp.htm": "LC", B + "constituicao/Emendas/Emc/quadro_emc.htm": "EC"}
    for tipo, hub in HUBS:
        _, url, raw = baixar((tipo, B + hub))
        for h in re.findall(r"""href\s*=\s*["']?([^"'\s>]+)""", decodificar(raw), re.IGNORECASE):
            u = urljoin(B + hub, html.unescape(h)).split("#")[0].replace("http://", "https://")
            if u.lower().startswith(B) and RE_QUADRO.search(u) and not re.search(r"quadro_cod|QuadroAGU|quadro_dec\.htm", u, re.I):
                t = "MP" if "/mpv/" in u.lower() else "DEL" if "decreto-lei" in u.lower() else "DEC" if "/decreto/" in u.lower() else tipo
                q.setdefault(u, t)
    return [(t, u) for u, t in q.items()]


def baixar(item):
    tipo, u = item
    for _ in range(3):
        try:
            r = requests.get(u, headers=H, timeout=25)
        except requests.RequestException:
            continue
        if r.status_code == 200:
            return tipo, u, r.content
        break
    return tipo, u, b""


def decodificar(raw: bytes) -> str:
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("windows-1252", errors="replace")


def limpar(s: str) -> str:
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", s))).strip()


def atos(tipo_quadro, url, raw) -> list:
    out = []
    for linha in re.split(r"(?i)<tr\b", decodificar(raw))[1:]:
        m = RE_ATO.match(limpar("<" + linha if linha.startswith("<") else re.sub(r"^[^>]*>", "", linha, count=1)))
        if not m:
            continue
        href = re.search(r"""href\s*=\s*["']?([^"'\s>]+)""", linha, re.IGNORECASE)
        tipo = next((k for k, _ in TIPOS if m.group(k)), tipo_quadro)
        txt = limpar(re.sub(r"^[^>]*>", "", linha, count=1))
        num = int(m.group("num").replace(".", ""))
        ano = int(m.group("ano"))
        ano += 1900 if 27 < ano < 100 else 2000 if ano < 100 else 0
        out.append({
            "codigo": f"{tipo}{num}{m.group('suf') or ''}", "tipo": tipo, "numero": num, "ano": ano,
            "ementa": txt[m.end():].strip()[:900], "url": urljoin(url, html.unescape(href.group(1))).split("#")[0] if href else None,
            "tributaria": bool(RE_TRIB.search(txt[m.end():])),
        })
    return out


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    todos, resumo = {}, []
    with ThreadPoolExecutor(12) as ex:
        for tipo, url, raw in ex.map(baixar, quadros()):
            lst = atos(tipo, url, raw)
            resumo.append({"tipo": tipo, "url": url, "atos": len(lst)})
            for a in lst:
                todos.setdefault((a["codigo"], a["ano"]), a)
    lst = sorted(todos.values(), key=lambda a: (a["tipo"], a["ano"], a["numero"]))
    (OUT / "indice_planalto.json").write_text(
        "[\n" + ",\n".join(json.dumps(a, ensure_ascii=False) for a in lst) + "\n]\n", encoding="utf-8")
    (OUT / "quadros.json").write_text(json.dumps(resumo, ensure_ascii=False, indent=1), encoding="utf-8")
    sem = [r["url"] for r in resumo if not r["atos"]]
    print(f"{len(lst)} atos, {sum(a['tributaria'] for a in lst)} com ementa tributária; sem quadro: {' '.join(sem)}")


if __name__ == "__main__":
    main()
