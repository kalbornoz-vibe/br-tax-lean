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
    # LINDB e seu regulamento, no fim para não renumerar o registro
    "DEL4657": f"{PLANALTO}/decreto-lei/Del4657compilado.htm",
    "DEC9830": f"{PLANALTO}/_Ato2019-2022/2019/Decreto/D9830.htm",
}

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
}

# Número com ordinal opcional (º, °, ou "o" das páginas antigas) e sufixo opcional depois dele.
# O sufixo é colado à letra maiúscula (`7º-A`, `8 o -A`), para não confundir com `Art. 1º - A União`.
_NUM = r"(\d+)(?:\s?[º°]|\s?o(?![a-zà-ú]))?(?:\s?-(?-i:([A-Z]{1,2}))(?![A-Za-zà-ú]))?"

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

STRIKE_OPEN, STRIKE_CLOSE = "\x01", "\x02"


def _num_label(num: str, suffix: Optional[str]) -> str:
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
    print(f"Using cached {dest} ({dest.stat().st_size:,} bytes)")
    return dest


# --- HTML -> blocos -------------------------------------------------------------------------


def decode(raw: bytes) -> str:
    try:
        return raw.decode("windows-1252")
    except UnicodeDecodeError:
        return raw.decode("utf-8", errors="replace")


def html_to_blocks(html_text: str) -> List[dict]:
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

    s = re.sub(r"\s+", " ", str(soup))
    s = re.sub(r"(?i)<\s*/?\s*(?:p|div|h[1-6]|tr|li|table)\b[^>]*>", "\n", s)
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
        full_text = " ".join("".join(full).split())
        if not full_text:
            continue
        blocks.append(
            {
                "text": " ".join("".join(active).split()) if not all_struck else full_text,
                "struck": all_struck,
            }
        )
    return blocks


def inactive_status(text: str) -> Optional[str]:
    """`revoked`/`vetoed` quando o bloco é só o rótulo do dispositivo seguido de revogação ou veto."""
    cleaned = re.sub(r"\([^)]*\)", "", text).strip(" .;-–—\"“”'")
    label_only = re.match(
        r"^(?:A\s?rt\.?\s*\d+\S*|§\s*\d+\S*|Parágrafo\s+único|[IVXLCDM]+(?:-[A-Z])?|[a-z]\))"
        r"\s*[\.\-–]?\s*(?:revogad[oa]|vetad[oa]|suprimid[oa])?\.?$",
        cleaned,
        re.IGNORECASE,
    )
    if not label_only:
        return None
    if re.search(r"\bvetad[oa]\b", text, re.IGNORECASE):
        return "vetoed"
    if re.search(r"\b(?:revogad[oa]|suprimid[oa])\b", text, re.IGNORECASE):
        return "revoked"
    return None


# --- blocos -> dispositivos -----------------------------------------------------------------


def parse_statute(code: str, html_path: Path) -> List[dict]:
    blocks = html_to_blocks(decode(html_path.read_bytes()))
    nodes: List[dict] = []

    curr_statute = code
    curr_art: Optional[str] = None
    curr_par: Optional[str] = None
    curr_inc: Optional[str] = None
    in_quoted_block = False
    quoted_seq = 0

    for b in blocks:
        text = b["text"]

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

        elif m_ali and curr_art and curr_inc:
            node_type = "alinea"
            base = f"{curr_statute}:{curr_art}" + (f":{curr_par}" if curr_par else "") + f":{curr_inc}"
            node_id = f"{base}:al.{m_ali.group(2)}"

        if node_id:
            if b["struck"]:
                status = "superseded"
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

    return nodes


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
