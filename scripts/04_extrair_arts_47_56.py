import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

target_nodes = []
for n in nodes:
    if n["statute"] == "LCP214" and n["status"] == "active":
        m = re.match(r"^LCP214:art\.(\d+)", n["id"])
        if m and 47 <= int(m.group(1)) <= 56:
            target_nodes.append(f"[{n['id']}] {n['text']}")

out = Path("data/ast_json/lcp214_arts_47_56.txt")
out.write_text("\n".join(target_nodes), encoding="utf-8")
print(f"Extraídos {len(target_nodes)} dispositivos dos arts. 47 a 56 para {out}")
