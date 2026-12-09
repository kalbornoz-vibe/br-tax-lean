import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

TARGET_LCP214 = set(range(342, 371)) | {542, 543, 544}
TARGET_ADCT = set(range(124, 136))

lcp_nodes = []
adct_nodes = []

for n in nodes:
    if n["status"] != "active":
        continue

    if n["statute"] == "LCP214":
        m = re.match(r"^LCP214:art\.(\d+)", n["id"])
        if m and int(m.group(1)) in TARGET_LCP214:
            lcp_nodes.append(f"[{n['id']}] {n['text']}")

    elif n["statute"] == "ADCT":
        m = re.match(r"^ADCT:art\.(\d+)", n["id"])
        if m and int(m.group(1)) in TARGET_ADCT:
            adct_nodes.append(f"[{n['id']}] {n['text']}")

out_lcp = Path("data/ast_json/lcp214_transicao_vigencia.txt")
out_lcp.write_text("\n".join(lcp_nodes), encoding="utf-8")

out_adct = Path("data/ast_json/adct_transicao_tributaria.txt")
out_adct.write_text("\n".join(adct_nodes), encoding="utf-8")

print(f"Extraídos {len(lcp_nodes)} dispositivos da LC 214 (arts. 342-370 e 542-544) -> {out_lcp}")
print(f"Extraídos {len(adct_nodes)} dispositivos do ADCT (arts. 124-135) -> {out_adct}")