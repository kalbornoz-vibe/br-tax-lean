import json
import re
from pathlib import Path
from bs4 import BeautifulSoup

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

# 1. Extrair arts. 499 a 541 da LC 214/2025 do AST limpo
arts_499_541 = []
for n in nodes:
    if n["statute"] == "LCP214" and n["status"] == "active":
        m = re.match(r"^LCP214:art\.(\d+)", n["id"])
        if m and 499 <= int(m.group(1)) <= 541:
            arts_499_541.append(f"[{n['id']}] {n['text']}")

out_499 = Path("data/ast_json/lcp214_arts_499_541.txt")
out_499.write_text("\n".join(arts_499_541), encoding="utf-8")
print(f"Extraídos {len(arts_499_541)} nós dos arts. 499 a 541 -> {out_499}")

# 2. Localizar todas as ocorrências de "Seção X" no HTML bruto da LC 214/2025
html_bytes = Path("data/raw_html/lcp214.html").read_bytes()
try:
    html_text = html_bytes.decode("windows-1252")
except UnicodeDecodeError:
    html_text = html_bytes.decode("utf-8", errors="replace")

soup = BeautifulSoup(html_text, "html.parser")
for tag in soup.find_all(["strike", "s", "del"]):
    tag.decompose()
for tag in soup.find_all(style=re.compile(r"line-through", re.IGNORECASE)):
    tag.decompose()

paragraphs = [" ".join(p.get_text(" ", strip=True).split()) for p in soup.find_all("p")]
paragraphs = [p for p in paragraphs if p]

secao_x_blocks = []
capturing = False
for idx, p in enumerate(paragraphs):
    if re.match(r"^Seção\s+X\b", p, re.IGNORECASE):
        capturing = True
        secao_x_blocks.append(f"\n=== {p} (parágrafo {idx}) ===")
        continue
    if capturing:
        # Para ao encontrar a próxima Seção (XI, I, etc.), Capítulo, Título ou Livro
        if re.match(r"^(?:Seção\s+(?:XI|[IVX]+)|Capítulo\s+|Título\s+|Livro\s+)", p, re.IGNORECASE) and not re.match(r"^Seção\s+X\b", p, re.IGNORECASE):
            capturing = False
        else:
            secao_x_blocks.append(p)

out_sec = Path("data/ast_json/lcp214_secao_x.txt")
out_sec.write_text("\n".join(secao_x_blocks), encoding="utf-8")
print(f"Extraídas {len(secao_x_blocks)} linhas das Seções X da LC 214 -> {out_sec}")
