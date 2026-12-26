"""Download e parsing dos textos compilados do Planalto em dispositivos com ID estável.

Usado por `01_parse_planalto.py` (corpus completo) e `11_extrair_pis_cofins_transicao.py`.

Decisões que corrigem a versão anterior do parser:
- O HTML do Planalto tem aninhamento quebrado (ex.: `<b><p></b>` no CTN, `</font></font>` antes de
  `Art. 187`). Com `soup.find_all("p")` esses parágrafos sumiam e os incisos seguintes eram
  pendurados no artigo anterior. Aqui o documento é serializado e cortado em blocos nas fronteiras
  de `<p>`, `<div>`, `<h*>`, `<tr>`, `<li>` e `<table>`, sem depender do aninhamento (o `lxml`
  foi descartado: trunca o HTML da CF em ~132 KB).
- O sufixo vem depois do ordinal (`Art. 7º-A`, `§ 1º-A`); a regex antiga só aceitava `Art. 26-A`.
- A fronteira CF/ADCT é o título em maiúsculas, não a primeira menção ao ADCT (que está no índice).
- Texto riscado não é apagado: o bloco inteiramente riscado vira nó `superseded` (redação anterior)
  e o trecho riscado dentro de um bloco ativo é removido do texto ativo. Revogados e vetados ficam
  no registro com `status` próprio.
"""

import hashlib
import html as html_lib
import json
import re
from collections import Counter
from datetime import date
from pathlib import Path
from typing import Dict, List, Optional

import requests
from bs4 import BeautifulSoup

RAW_DIR = Path("data/raw_html")
AST_DIR = Path("data/ast_json")
MANIFEST = Path("data/raw_manifest.json")

PLANALTO = "https://www.planalto.gov.br/ccivil_03"

# Código -> URL do texto compilado. O arquivo local é data/raw_html/<código em minúsculas>.html.
STATUTES: Dict[str, str] = {
    "CTN": f"{PLANALTO}/leis/l5172compilado.htm",
    "CF88": f"{PLANALTO}/constituicao/constituicao.htm",
    "EC132": f"{PLANALTO}/constituicao/emendas/emc/emc132.htm",
    "LCP214": f"{PLANALTO}/leis/lcp/lcp214.htm",
    "DEC12955": f"{PLANALTO}/_ato2023-2026/2026/decreto/d12955.htm",
    "LEI9718": f"{PLANALTO}/leis/l9718compilada.htm",
    "LEI10637": f"{PLANALTO}/leis/2002/l10637compilado.htm",
    "LEI10833": f"{PLANALTO}/leis/2003/l10.833.htm",
    # ICMS e ISS: normas gerais federais cruzadas com a transição
    "LC87": f"{PLANALTO}/leis/lcp/lcp87.htm",
    "LC116": f"{PLANALTO}/leis/lcp/lcp116.htm",
    "LC160": f"{PLANALTO}/leis/lcp/lcp160.htm",
    "LC24": f"{PLANALTO}/leis/lcp/lcp24.htm",
    "DEL406": f"{PLANALTO}/decreto-lei/del0406.htm",
    "LC192": f"{PLANALTO}/leis/lcp/lcp192.htm",
}

# Demais normas federais: `data/corpus/corpus.json`, gerado por `00b_baixar_corpus.py`.
CORPUS = Path("data/corpus/corpus.json")
if CORPUS.exists():
    for _cod, _m in json.loads(CORPUS.read_text(encoding="utf-8")).items():
        STATUTES.setdefault(_cod, _m["url"])

# Acrescentadas em 26/12/2026 (LINDB e seu regulamento). Ficam no fim da ordem de leitura para não renumerar o
# `seq` das demais normas, usado por `vigencia.json` e `remissoes.json`.
for _cod in ("DEL4657", "DEC9830"):
    if _cod in STATUTES:
        STATUTES[_cod] = STATUTES.pop(_cod)

# Regulamento anexo a um decreto: numeração própria, que recomeça no art. 1º. Sem código aqui, o anexo
# de uma norma X vira `X-ANEXO`.
ANEXOS = {"DEC9580": "RIR", "DEC3048": "RPS"}

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
}

# Número com ordinal opcional (º, °, ou "o" das páginas antigas) e sufixo opcional depois dele.
# O sufixo é colado à letra maiúscula (`7º-A`, `8 o -A`), para não confundir com `Art. 1º - A União`.
_NUM = r"(\d{1,3}(?:\.\d{3})+|\d+)(?:\s?[º°]|\s?o(?![a-zà-ú]))?(?:\s?-(?-i:([A-Z]{1,2}))(?![A-Za-zà-ú]))?"

# `Art` em maiúscula: `art. 1º da Lei nº ...` no início de um bloco é remissão, não cabeçalho.
# `Art<b>. </b> 2º` (LC 214) vira `Art . 2º` depois de tirar as tags.
RE_ART = re.compile(r'^\s*(["“\']?)\s*(?-i:A\s?rt)\s*\.?\s*' + _NUM + r"\s*\.?\s*[\.\-–]?\s*(.*)", re.IGNORECASE)
# Depois do número, `da Lei`, `do Decreto`, `, caput` etc. indicam remissão (ex.: fragmentos do Decreto 12.955).
# Só minúsculas: o caput começa com maiúscula (`Art. 5º A lei`), a remissão segue com minúscula.
RE_CITATION_TAIL = re.compile(r"^(?:[,;)]|(?:da|do|das|dos|desta|deste|e|a|ao|até)\s)")
RE_PAR_REMISSAO = re.compile(r"^d(?:o|a|este|esta)\s+(?:art\b|artigo\b|caput\b)")
RE_PAR = re.compile(
    r'^\s*(["“\']?)\s*(?:§\s*' + _NUM + r"|Parágrafo\s+único)\s*\.?\s*[\.\-–]?\s*(.*)", re.IGNORECASE
)
RE_INC = re.compile(r'^\s*(["“\']?)\s*([IVXLCDM]+(?:-[A-Z])?)\s*[-–—]\s*(.*)')
RE_ALI = re.compile(r'^\s*(["“\']?)\s*([a-z](?:-[A-Z])?)\)\s*(.*)')

RE_ITEM = re.compile(r'^\s*(["“\']?)\s*(\d{1,2})\s*(?:[.)]|[-–—])\s*(?=[^\d\s])(.*)')
# Títulos de anexo e de regulamento aprovado por decreto; o que vem depois não pertence ao último artigo.
RE_ANEXO = re.compile(r"^(?:ANEXO|Anexo)(?:\s+([IVXLC]+(?:-[A-Z])?|[ÚU]NICO|único|\d+))?\b(?!\s+(?:a|à|ao|d[aeo]s?|que|desta|deste)\s+(?:[a-z]|est))")
RE_REGULAMENTO = re.compile(r"^(?:REGULAMENTO|ESTATUTO|REGIMENTO|CONVENÇÃO)\b[^a-z]*$")
RE_RUBRICA = re.compile(r"^(?:(?:LIVRO|PARTE|T[ÍI]TULO|CAP[ÍI]TULO|Cap[íi]tulo|T[íi]tulo|Se[çc][ãa]o|SE[ÇC][ÃA]O|Subse[çc][ãa]o|SUBSE[ÇC][ÃA]O)\b|[^a-z]{1,120}$)")

RE_ADCT_TITLE = re.compile(r"^ATO DAS DISPOSIÇÕES CONSTITUCIONAIS TRANSITÓRIAS\b")

RE_REF = re.compile(
    r"\b(?:art(?:s|igo|igos)?\.?\s*\d+(?:\s?[º°])?(?:-[A-Z])?|"
    r"§\s*\d+(?:\s?[º°])?(?:-[A-Z])?|parágrafo\s+(?:único|anterior|\d+\.?[º°]?)|"
    r"inciso\s+[IVXLCDM]+(?:-[A-Z])?|alínea\s+[a-z](?:-[A-Z])?|caput)\b",
    re.IGNORECASE,
)

RE_NOTE = re.compile(
    r"\((?:Redação\s+dada|Incluíd[oa]|Acrescid[oa]|Revogad[oa]|Vetad[oa]|Renumerad[oa]|Vigência|"
    r"Produção\s+de\s+efeitos?|Vide)[^()]*\)",
    re.IGNORECASE,
)

STRIKE_OPEN, STRIKE_CLOSE, ROW = "\x01", "\x02", "\x03"


def _num_label(num: str, suffix: Optional[str]) -> str:
    num = num.replace(".", "")
    return f"{num}-{suffix.upper()}" if suffix else num


# --- download e manifesto -------------------------------------------------------------------


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_manifest() -> dict:
    return json.loads(MANIFEST.read_text(encoding="utf-8")) if MANIFEST.exists() else {}


def save_manifest(manifest: dict) -> None:
    MANIFEST.write_text(json.dumps(manifest, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def fetch(code: str, refresh: bool = False) -> Path:
    """Garante o snapshot local de `code`. Sem `refresh`, usa o arquivo em cache e confere o hash
    registrado no manifesto; com `refresh`, baixa de novo e atualiza o manifesto."""
    RAW_DIR.mkdir(parents=True, exist_ok=True)
    url = STATUTES[code]
    dest = RAW_DIR / f"{code.lower()}.html"
    manifest = load_manifest()

    if refresh or not dest.exists():
        print(f"Downloading {code} from {url} ...")
        resp = requests.get(url, headers=HEADERS, timeout=60)
        resp.raise_for_status()
        dest.write_bytes(resp.content)
        manifest[code] = {
            "url": url,
            "file": dest.as_posix(),
            "sha256": _sha256(dest),
            "bytes": dest.stat().st_size,
            "retrieved": date.today().isoformat(),
        }
        save_manifest(manifest)
        print(f"  Saved {dest.stat().st_size:,} bytes")
        return dest

    entry = manifest.get(code)
    if entry and entry["sha256"] != _sha256(dest):
        raise RuntimeError(
            f"{dest} não confere com o hash do manifesto ({entry['retrieved']}). "
            "Restaure o snapshot ou rode com --refresh para registrar um novo."
        )
    return dest


# --- HTML -> blocos -------------------------------------------------------------------------


def decode(raw: bytes) -> str:
    """UTF-8 primeiro: uma página UTF-8 quase sempre também decodifica em windows-1252, só que como
    mojibake (`Ã§`). O contrário não ocorre: texto acentuado em windows-1252 não é UTF-8 válido."""
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("windows-1252", errors="replace")


def _juntar_linhas_de_tabela(soup) -> None:
    """Uma linha de tabela de dados vira um bloco só (`célula | célula`), marcado com ROW. Tabelas de
    leiaute, com dispositivos dentro das células, ficam como estão."""
    for tr in soup.find_all("tr"):
        if tr.find(["tr", "table"]):
            continue
        cels = [re.sub(r"\s+", " ", c.get_text(" ")).strip() for c in tr.find_all(["td", "th"], recursive=False)]
        visiveis = [c.strip(STRIKE_OPEN + STRIKE_CLOSE + " ") for c in cels]
        if sum(bool(v) for v in visiveis) < 2 or any(len(v) > 1500 for v in visiveis):
            continue
        if any(r.match(v) for v in visiveis for r in (RE_ART, RE_PAR, RE_INC, RE_ALI)):
            continue
        tr.clear()
        tr.append(ROW + " | ".join(cels))


# Primeiras normas do registro: extraídas trocando toda tag por espaço, o que às vezes parte palavras
# (`A rt. 109`). Mantido nelas para não mudar os hashes citados pelos modelos; nas demais, tag de
# formatação não vira espaço, como no navegador.
TAG_VIRA_ESPACO = {"CTN", "CF88", "EC132", "LCP214", "DEC12955", "LEI9718", "LEI10637", "LEI10833",
                   "LC87", "LC116", "LC160", "LC24", "DEL406", "LC192"}


def html_to_blocks(html_text: str, tag_vira_espaco: bool = True) -> List[dict]:
    """Corta o documento em blocos de texto. Cada bloco traz o texto ativo (sem trechos riscados)
    e se estava inteiramente riscado."""
    soup = BeautifulSoup(html_text, "html.parser")
    for tag in soup.find_all(["script", "style"]):
        tag.decompose()
    struck = soup.find_all(["strike", "s", "del"]) + soup.find_all(
        style=re.compile(r"line-through", re.IGNORECASE)
    )
    for tag in struck:
        tag.insert(0, STRIKE_OPEN)
        tag.append(STRIKE_CLOSE)

    _juntar_linhas_de_tabela(soup)

    s = re.sub(r"\s+", " ", str(soup))
    s = re.sub(r"(?i)<\s*/?\s*(?:p|div|h[1-6]|tr|li|table)\b[^>]*>", "\n", s)
    if not tag_vira_espaco:
        s = re.sub(r"(?i)<\s*/?\s*(?:br|td|th|hr)\b[^>]*>", " ", s)
        s = re.sub(r"<[^>]+>", "", s)
        s = html_lib.unescape(s).translate({0xAD: "-", 0x2010: "-", 0x2011: "-", 0x200B: None})
    else:
        s = re.sub(r"<[^>]+>", " ", s)
        s = html_lib.unescape(s)

    blocks = []
    depth = 0
    for line in s.split("\n"):
        active, full = [], []
        all_struck = True
        for ch in line:
            if ch == STRIKE_OPEN:
                depth += 1
            elif ch == STRIKE_CLOSE:
                depth = max(0, depth - 1)
            else:
                full.append(ch)
                if depth == 0:
                    active.append(ch)
                    if not ch.isspace():
                        all_struck = False
        row = ROW in full
        full_text = " ".join("".join(full).replace(ROW, "").split())
        if not full_text:
            continue
        # Dispositivo riscado com a nota fora do risco (`<strike>Art. 1º ...</strike> (Revogado pela ...)`):
        # o texto ativo seria só a nota, e o dispositivo sumiria do registro.
        revogado = False
        if not all_struck and len(active) < len(full):
            resto = RE_NOTE.sub("", "".join(active))
            if not re.search(r"\w", resto) and re.search(r"\w", RE_NOTE.sub("", full_text)):
                all_struck = True
                revogado = bool(re.search(r"\(\s*Revogad", "".join(active), re.IGNORECASE))
        blocks.append(
            {
                "revogado": revogado,
                "text": " ".join("".join(active).replace(ROW, "").split()) if not all_struck else full_text,
                "struck": all_struck,
                "row": row,
            }
        )
    return blocks


RE_ROTULO = re.compile(
    r"^(?:A\s?rts?\.?\s*\d+[\dº°oª.\-A-Z]*|§+\s*\d+[\dº°oª.\-A-Z]*|Parágrafo\s+único|[IVXLCDM]+(?:-[A-Z])?(?![A-Za-z])|[a-z]{1,2}\)|\d+\s*[.\-–)])"
    r"(?:\s*(?:,|e|a|ao)\s*\d+[\dº°oª.\-A-Z]*)*"
)
RE_INATIVO = re.compile(r"\b(revogad[oa]s?|vetad[oa]s?|suprimid[oa]s?)\b|vig[êe]ncia\s+encerrada", re.IGNORECASE)


def inactive_status(text: str) -> Optional[str]:
    """`revoked`/`vetoed` quando o bloco é só o rótulo do dispositivo seguido de revogação, veto ou fim de vigência."""
    if not RE_INATIVO.search(text):
        return None
    resto = re.sub(r"\([^)]*\)", " ", text).strip(" .;-–—\"“”'")
    resto = RE_ROTULO.sub("", resto, count=1)
    resto = RE_INATIVO.sub(" ", resto)
    resto = re.sub(r"(?i)vig[êe]ncia|produç[ãa]o de efeitos?", " ", resto)
    if re.search(r"\w{2}", resto):
        return None
    return "vetoed" if re.search(r"\bvetad[oa]s?\b", text, re.IGNORECASE) else "revoked"


# --- blocos -> dispositivos -----------------------------------------------------------------


def parse_statute(code: str, html_path: Path) -> List[dict]:
    blocks = html_to_blocks(decode(html_path.read_bytes()), code in TAG_VIRA_ESPACO)
    nodes: List[dict] = []

    curr_statute = code
    curr_art: Optional[str] = None
    curr_par: Optional[str] = None
    curr_inc: Optional[str] = None
    in_quoted_block = False
    quoted_seq = 0
    base_ctx: Optional[str] = None  # último dispositivo, a que se prendem itens, linhas e continuações
    cont: Counter = Counter()
    vez: Counter = Counter()
    anexo_pendente = False

    for b in blocks:
        text = b["text"]

        if not b["row"] and base_ctx and not b["struck"] and len(text) < 220 and not in_quoted_block:
            m_anexo = RE_ANEXO.match(text)
            if m_anexo or RE_REGULAMENTO.match(text):
                anexo_pendente = True
                curr_art = curr_par = curr_inc = None
                rot = (m_anexo.group(1) if m_anexo else None) or "unico"
                base_ctx = f"{curr_statute}:anexo.{rot.upper() if rot != 'unico' else rot}"
                vez[base_ctx] += 1
                if vez[base_ctx] > 1:  # o mesmo anexo em mais de uma redação na página
                    base_ctx += f".v{vez[base_ctx]}"
                nodes.append({"id": base_ctx, "statute": curr_statute, "type": "anexo", "status": "active",
                              "text": text, "notes": RE_NOTE.findall(text)})
                continue
        if nodes and nodes[-1]["type"] == "anexo" and RE_NOTE.fullmatch(text):
            nodes[-1]["text"] += " " + text  # vigência e redação do anexo vêm logo abaixo do título
            nodes[-1]["notes"].append(text)
            continue

        if code == "CF88" and RE_ADCT_TITLE.match(text):
            curr_statute = "ADCT"
            curr_art = curr_par = curr_inc = None
            in_quoted_block = False
            continue

        m_art = RE_ART.match(text)
        if m_art and RE_CITATION_TAIL.match(m_art.group(4)):
            m_art = None
        m_par = RE_PAR.match(text)
        # `§ 4º do art. 1º ...` no início de um bloco é remissão quebrada pelo HTML (Decreto 9.830, art. 10, § 5º)
        if m_par and m_par.group(2) and RE_PAR_REMISSAO.match(m_par.group(4)):
            m_par = None
        m_inc = RE_INC.match(text)
        m_ali = RE_ALI.match(text)

        node_type = node_id = None

        if m_art:
            art_label = f"art.{_num_label(m_art.group(2), m_art.group(3))}"
            if m_art.group(1):
                # Artigo citado dentro de norma alteradora (ex.: EC 132, LC 214 arts. 499-541)
                in_quoted_block = True
                quoted_seq += 1
                parent_art = curr_art.split(":q")[0] if curr_art else "art.0"
                curr_art = f"{parent_art}:q{quoted_seq}.{art_label}"
            else:
                in_quoted_block = False
                if anexo_pendente and art_label == "art.1" and code != "CF88" and not b["struck"]:
                    curr_statute = ANEXOS.get(code, f"{code}-ANEXO")
                anexo_pendente = False
                curr_art = art_label
            curr_par = curr_inc = None
            node_type = "artigo"
            node_id = f"{curr_statute}:{curr_art}"

        elif m_par and curr_art:
            if m_par.group(1) and not in_quoted_block:
                in_quoted_block = True
                quoted_seq += 1
                curr_art = f"{curr_art}:q{quoted_seq}"
            par_num = _num_label(m_par.group(2), m_par.group(3)) if m_par.group(2) else "unico"
            curr_par = f"par.{par_num}"
            curr_inc = None
            node_type = "paragrafo"
            node_id = f"{curr_statute}:{curr_art}:{curr_par}"

        elif m_inc and curr_art:
            if m_inc.group(1) and not in_quoted_block:
                in_quoted_block = True
                quoted_seq += 1
                curr_art = f"{curr_art}:q{quoted_seq}"
            curr_inc = f"inc.{m_inc.group(2)}"
            node_type = "inciso"
            base = f"{curr_statute}:{curr_art}" + (f":{curr_par}" if curr_par else "")
            node_id = f"{base}:{curr_inc}"

        elif m_ali and curr_art:
            node_type = "alinea"
            base = f"{curr_statute}:{curr_art}" + (f":{curr_par}" if curr_par else "") + (f":{curr_inc}" if curr_inc else "")
            node_id = f"{base}:al.{m_ali.group(2)}"

        if node_id:
            base_ctx = node_id
        elif base_ctx and re.search(r"\w", text) and not RE_NOTE.fullmatch(text):
            # Conteúdo que não abre dispositivo: linha de tabela, item numerado ou continuação do texto
            m_item = RE_ITEM.match(text)
            if b["row"]:
                node_type, rot = "linha", "lin"
            elif RE_RUBRICA.match(text) and re.search(r"[A-Za-zÀ-ú]", text) and not re.search(r"\d+[.,]\d", text):
                node_type = None
            elif m_item and ":anexo." not in base_ctx:
                node_type, node_id = "item", f"{base_ctx}:item.{m_item.group(2)}"
            elif (nodes and nodes[-1]["id"].startswith(base_ctx) and nodes[-1]["type"] != "linha" and not b["struck"]
                  and nodes[-1]["status"] == "active" and re.match(r"[a-zà-ú(,;]", text)
                  and not re.search(r"""[.;:)”"…]\s*$""", nodes[-1]["text"])):
                # Frase cortada pelo HTML (`... o imposto previsto no` / `art. 156-A da ...`): mesma frase, mesmo nó
                nodes[-1]["text"] += " " + text
                nodes[-1]["notes"] = RE_NOTE.findall(nodes[-1]["text"])
                node_type = None
            else:
                node_type, rot = "texto", "txt"
            if node_type in ("linha", "texto"):
                cont[(base_ctx, rot)] += 1
                node_id = f"{base_ctx}:{rot}.{cont[(base_ctx, rot)]}"

        if node_id:
            if b["struck"]:
                status = "revoked" if b["revogado"] else "superseded"
            else:
                status = inactive_status(text) or "active"
            nodes.append(
                {
                    "id": node_id,
                    "statute": curr_statute,
                    "type": node_type,
                    "status": status,
                    "text": text,
                    "notes": RE_NOTE.findall(text),
                }
            )

    # Mais de um dispositivo ativo com o mesmo ID (redação antiga não riscada, texto alterador sem aspas,
    # republicação na mesma página): quem lê precisa conferir qual vale.
    rep = Counter(n["id"] for n in nodes if n["status"] == "active")
    for n in nodes:
        if n["status"] == "active" and rep[n["id"]] > 1:
            n["ambiguo"] = True
    return nodes


NODES_DIR = AST_DIR / "nodes"


def load_nodes(statutes=None) -> List[dict]:
    """Registro inteiro, ou só das normas pedidas (código do snapshot: `CF88` traz também o ADCT)."""
    out = []
    for f in [NODES_DIR / f"{c}.json" for c in statutes] if statutes else sorted(NODES_DIR.glob("*.json")):
        out.extend(json.loads(f.read_text(encoding="utf-8")))
    return sorted(out, key=lambda n: n["seq"])


def extract_candidates(all_nodes: List[dict]) -> List[dict]:
    seen_active_ids = set()
    candidates = []

    for node in all_nodes:
        if node["status"] != "active":
            continue
        nid = node["id"]
        text = node["text"]

        if nid in seen_active_ids:
            candidates.append(
                {
                    "source_id": nid,
                    "flag_type": "duplicate_numbering",
                    "text": text,
                    "context_snippet": f"Duplicate active node ID detected: {nid}",
                }
            )
        seen_active_ids.add(nid)

        text_for_parens = re.sub(r'^\s*["“\']?\s*[a-z](?:-[A-Z])?\)', "", text)
        if text_for_parens.count("(") != text_for_parens.count(")"):
            candidates.append(
                {
                    "source_id": nid,
                    "flag_type": "unclosed_parenthesis",
                    "text": text,
                    "context_snippet": f"Open '('={text_for_parens.count('(')}, Close ')'={text_for_parens.count(')')}",
                }
            )

        refs = RE_REF.findall(text)
        if refs:
            candidates.append(
                {
                    "source_id": nid,
                    "flag_type": "citation_check",
                    "text": text,
                    "extracted_refs": sorted(set(refs)),
                }
            )

    return candidates
