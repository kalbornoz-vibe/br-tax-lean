import json
import re
from pathlib import Path
import requests
from bs4 import BeautifulSoup

RAW_DIR = Path("data/raw_html")
AST_DIR = Path("data/ast_json")
RAW_DIR.mkdir(parents=True, exist_ok=True)
AST_DIR.mkdir(parents=True, exist_ok=True)

PIS_COFINS_URLS = {
    "LEI9718": "https://www.planalto.gov.br/ccivil_03/leis/l9718compilada.htm",
    "LEI10637": "https://www.planalto.gov.br/ccivil_03/leis/2002/l10637compilado.htm",
    "LEI10833": "https://www.planalto.gov.br/ccivil_03/leis/2003/l10.833.htm",
}

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
}

RE_ART = re.compile(r'^\s*(["“\']?)\s*Art\.?\s*(\d+(?:-[A-Z])?)\.?\s*[º°]?\s*[\.\-]?\s*(.*)', re.IGNORECASE)
RE_PAR = re.compile(r'^\s*(["“\']?)\s*(?:§\s*(\d+(?:-[A-Z])?)\.?\s*[º°]?|Parágrafo\s+único)\s*[\.\-]?\s*(.*)', re.IGNORECASE)
RE_INC = re.compile(r'^\s*(["“\']?)\s*([IVXLCDM]+(?:-[A-Z])?)\s*[-–—]\s*(.*)')
RE_ALI = re.compile(r'^\s*(["“\']?)\s*([a-z](?:-[A-Z])?)\)\s*(.*)')

def download_and_parse(code: str, url: str) -> list[dict]:
    dest = RAW_DIR / f"{code.lower()}.html"
    if not dest.exists() or dest.stat().st_size < 10_000:
        print(f"Downloading {code} from {url} ...")
        resp = requests.get(url, headers=HEADERS, timeout=30)
        resp.raise_for_status()
        dest.write_bytes(resp.content)
        print(f"  Saved {dest.stat().st_size:,} bytes")
    else:
        print(f"Using cached {dest} ({dest.stat().st_size:,} bytes)")

    raw_bytes = dest.read_bytes()
    try:
        html_text = raw_bytes.decode("windows-1252")
    except UnicodeDecodeError:
        html_text = raw_bytes.decode("utf-8", errors="replace")

    soup = BeautifulSoup(html_text, "html.parser")
    for tag in soup.find_all(["strike", "s", "del"]):
        tag.decompose()
    for tag in soup.find_all(style=re.compile(r"line-through", re.IGNORECASE)):
        tag.decompose()

    nodes = []
    curr_art = curr_par = curr_inc = None

    for p in soup.find_all("p"):
        text = " ".join(p.get_text(" ", strip=True).split())
        if not text:
            continue
        if re.match(r"^\((?:Revogad[oa]|Vetad[oa]|Suprimid[oa])\b", text, re.IGNORECASE):
            continue

        m_art = RE_ART.match(text)
        m_par = RE_PAR.match(text)
        m_inc = RE_INC.match(text)
        m_ali = RE_ALI.match(text)

        node_id = None
        if m_art and not m_art.group(1):
            curr_art = f"art.{m_art.group(2)}"
            curr_par = curr_inc = None
            node_id = f"{code}:{curr_art}"
        elif m_par and curr_art and not m_par.group(1):
            par_num = m_par.group(2) if m_par.group(2) else "unico"
            curr_par = f"par.{par_num}"
            curr_inc = None
            node_id = f"{code}:{curr_art}:{curr_par}"
        elif m_inc and curr_art and not m_inc.group(1):
            curr_inc = f"inc.{m_inc.group(2)}"
            base = f"{code}:{curr_art}" + (f":{curr_par}" if curr_par else "")
            node_id = f"{base}:{curr_inc}"
        elif m_ali and curr_art and curr_inc and not m_ali.group(1):
            ali = f"al.{m_ali.group(2)}"
            base = f"{code}:{curr_art}" + (f":{curr_par}" if curr_par else "") + f":{curr_inc}"
            node_id = f"{base}:{ali}"

        if node_id:
            nodes.append({"id": node_id, "statute": code, "status": "active", "text": text})

    return nodes

def main():
    pc_nodes = []
    for code, url in PIS_COFINS_URLS.items():
        parsed = download_and_parse(code, url)
        print(f"Parsed {code}: {len(parsed)} active nodes")
        pc_nodes.extend(parsed)

    # Dispositivos centrais:
    # - Lei 9.718/1998 (cumulativo): arts. 2º, 3º (faturamento, exclusões de vendas canceladas/devolvidas) e 8º (alíquotas)
    # - Leis 10.637/2002 e 10.833/2003 (não cumulativo): arts. 1º a 6º, 8º, 10, 15 e 17
    core_pc = []
    for n in pc_nodes:
        m = re.match(r"^(LEI9718|LEI10637|LEI10833):art\.(\d+)", n["id"])
        if not m:
            continue
        law, art_num = m.group(1), int(m.group(2))
        if law == "LEI9718" and art_num in {2, 3, 8}:
            core_pc.append(f"[{n['id']}] {n['text']}")
        elif law in {"LEI10637", "LEI10833"} and art_num in {1, 2, 3, 4, 5, 6, 8, 10, 15, 17}:
            core_pc.append(f"[{n['id']}] {n['text']}")

    # Cruzar com regras de transição de PIS/COFINS, regime cumulativo e estoque de abertura
    existing = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))
    trans_refs = []
    pat = re.compile(
        r"\b(?:PIS|Pasep|Cofins|9\.718|10\.637|10\.833|cumulativ[oa]|estoque\s+de\s+abertura)\b",
        re.IGNORECASE,
    )
    for n in existing:
        if n["status"] == "active" and n["statute"] in {"LCP214", "EC132", "DEC12955"}:
            if pat.search(n["text"]):
                trans_refs.append(f"[{n['id']}] {n['text']}")

    out_pc = AST_DIR / "pis_cofins_core.txt"
    out_pc.write_text("\n".join(core_pc), encoding="utf-8")

    out_tr = AST_DIR / "transicao_pis_cofins_refs.txt"
    out_tr.write_text("\n".join(trans_refs), encoding="utf-8")

    print(f"\nExtraídos {len(core_pc)} nós centrais (Lei 9.718 + 10.637 + 10.833) -> {out_pc}")
    print(f"Extraídos {len(trans_refs)} nós da Reforma citando PIS/COFINS/cumulativo/estoque -> {out_tr}")

if __name__ == "__main__":
    main()