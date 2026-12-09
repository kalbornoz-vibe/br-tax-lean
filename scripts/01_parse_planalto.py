import json
import re
from pathlib import Path
from typing import Dict, List, Optional
import requests
from bs4 import BeautifulSoup

RAW_DIR = Path("data/raw_html")
AST_DIR = Path("data/ast_json")
RAW_DIR.mkdir(parents=True, exist_ok=True)
AST_DIR.mkdir(parents=True, exist_ok=True)

STATUTES = {
    "CTN": "https://planalto.gov.br",
    "CF88": "https://planalto.gov.br",
    "EC132": "https://planalto.gov.br",
    "LCP214": "https://planalto.gov.br",
    "DEC12955": "https://planalto.gov.br",
}

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
}

# 1. Suporte a ordinais com ponto (ex: "Art. 1.º-A", "§ 5.º-C") e detecção de aspas iniciais
RE_ART = re.compile(
    r'^\s*(["“\']?)\s*Art\.?\s*(\d+(?:-[A-Z])?)\.?\s*[º°]?\s*[\.\-]?\s*(.*)',
    re.IGNORECASE,
)
RE_PAR = re.compile(
    r'^\s*(["“\']?)\s*(?:§\s*(\d+(?:-[A-Z])?)\.?\s*[º°]?|Parágrafo\s+único)\s*[\.\-]?\s*(.*)',
    re.IGNORECASE,
)
RE_INC = re.compile(r'^\s*(["“\']?)\s*([IVXLCDM]+(?:-[A-Z])?)\s*[-–—]\s*(.*)')
RE_ALI = re.compile(r'^\s*(["“\']?)\s*([a-z](?:-[A-Z])?)\)\s*(.*)')

RE_REF = re.compile(
    r"\b(?:art(?:s|igo|igos)?\.?\s*\d+(?:-[A-Z])?\.?[º°]?|"
    r"§\s*\d+(?:-[A-Z])?\.?[º°]?|parágrafo\s+(?:único|anterior|\d+\.?[º°]?)|"
    r"inciso\s+[IVXLCDM]+(?:-[A-Z])?|alínea\s+[a-z](?:-[A-Z])?|caput)\b",
    re.IGNORECASE,
)


def download_statutes() -> Dict[str, Path]:
    paths = {}
    for code, url in STATUTES.items():
        dest = RAW_DIR / f"{code.lower()}.html"
        if not dest.exists() or dest.stat().st_size < 10_000:
            print(f"Downloading {code} from {url} ...")
            resp = requests.get(url, headers=HEADERS, timeout=30)
            resp.raise_for_status()
            dest.write_bytes(resp.content)
            print(f"  Saved {dest.stat().st_size:,} bytes")
        else:
            print(f"Using cached {dest} ({dest.stat().st_size:,} bytes)")
        paths[code] = dest
    return paths


def strip_strikethroughs(soup: BeautifulSoup) -> None:
    """Remove todos os elementos riscados (revogados/superados) do DOM."""
    for tag in soup.find_all(["strike", "s", "del"]):
        tag.decompose()
    for tag in soup.find_all(style=re.compile(r"line-through", re.IGNORECASE)):
        tag.decompose()


def is_inactive_text(text: str) -> bool:
    """Identifica dispositivos revogados ou vetados sem conteúdo normativo ativo."""
    cleaned = re.sub(r"\([^)]*\)", "", text).strip(" .;-–—\"“”'")
    # Sobrou apenas o rótulo do dispositivo (ex: "§ 2º (VETADO)", "a) revogada;")
    if re.match(
        r"^(?:Art\.?\s*\d+(?:-[A-Z])?\.?[º°]?|§\s*\d+(?:-[A-Z])?\.?[º°]?|Parágrafo\s+único|[IVXLCDM]+|[a-z]\))\s*(?:revogad[oa]|vetad[oa]|suprimid[oa])?$",
        cleaned,
        re.IGNORECASE,
    ):
        if re.search(r"\b(?:revogad[oa]|vetad[oa]|suprimid[oa])\b", text, re.IGNORECASE):
            return True
    return False


def parse_html_to_nodes(code: str, html_path: Path) -> List[dict]:
    raw_bytes = html_path.read_bytes()
    try:
        html_text = raw_bytes.decode("windows-1252")
    except UnicodeDecodeError:
        html_text = raw_bytes.decode("utf-8", errors="replace")

    soup = BeautifulSoup(html_text, "html.parser")
    strip_strikethroughs(soup)
    nodes = []

    curr_statute = code
    curr_art: Optional[str] = None
    curr_par: Optional[str] = None
    curr_inc: Optional[str] = None
    in_quoted_block = False
    quoted_seq = 0

    for p in soup.find_all("p"):
        text = " ".join(p.get_text(" ", strip=True).split())
        if not text:
            continue

        # 2. Detectar transição da CF/88 para o ADCT
        if code == "CF88" and re.search(
            r"ATO\s+DAS\s+DISPOSIÇÕES\s+CONSTITUCIONAIS\s+TRANSITÓRIAS",
            text,
            re.IGNORECASE,
        ):
            curr_statute = "ADCT"
            curr_art = None
            curr_par = None
            curr_inc = None
            in_quoted_block = False
            continue

        if is_inactive_text(text):
            continue

        m_art = RE_ART.match(text)
        m_par = RE_PAR.match(text)
        m_inc = RE_INC.match(text)
        m_ali = RE_ALI.match(text)

        node_type = None
        node_id = None

        if m_art:
            has_quote = bool(m_art.group(1))
            art_label = f"art.{m_art.group(2)}"
            if has_quote:
                # Artigo citado dentro de norma alteradora (ex: EC 132 ou Art. 517 LC 214)
                in_quoted_block = True
                quoted_seq += 1
                parent_art = curr_art.split(":q")[0] if curr_art else "art.0"
                curr_art = f"{parent_art}:q{quoted_seq}.{art_label}"
            else:
                in_quoted_block = False
                curr_art = art_label

            curr_par = None
            curr_inc = None
            node_type = "artigo"
            node_id = f"{curr_statute}:{curr_art}"

        elif m_par and curr_art:
            if m_par.group(1) and not in_quoted_block:
                in_quoted_block = True
                quoted_seq += 1
                curr_art = f"{curr_art}:q{quoted_seq}"
            par_num = m_par.group(2) if m_par.group(2) else "unico"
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
            ali = f"al.{m_ali.group(2)}"
            node_type = "alinea"
            base = (
                f"{curr_statute}:{curr_art}"
                + (f":{curr_par}" if curr_par else "")
                + f":{curr_inc}"
            )
            node_id = f"{base}:{ali}"

        if node_id:
            nodes.append(
                {
                    "id": node_id,
                    "statute": curr_statute,
                    "type": node_type,
                    "status": "active",
                    "text": text,
                }
            )

    return nodes


def extract_candidates(all_nodes: List[dict]) -> List[dict]:
    seen_active_ids = set()
    candidates = []

    for node in all_nodes:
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
                    "extracted_refs": list(set(refs)),
                }
            )

    return candidates


def main():
    print("Starting clean Planalto statutory parser...")
    paths = download_statutes()
    all_nodes = []
    for code, path in paths.items():
        nodes = parse_html_to_nodes(code, path)
        print(f"Parsed {code}: {len(nodes)} active structural nodes")
        all_nodes.extend(nodes)

    (AST_DIR / "all_nodes.json").write_text(
        json.dumps(all_nodes, ensure_ascii=False, indent=2), encoding="utf-8"
    )

    candidates = extract_candidates(all_nodes)
    (AST_DIR / "candidates.json").write_text(
        json.dumps(candidates, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    print(f"Saved {len(candidates)} candidate checks to data/ast_json/candidates.json")


if __name__ == "__main__":
    main()
