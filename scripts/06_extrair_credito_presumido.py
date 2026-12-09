import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

TARGET_LCP214 = set(range(47, 57)) | set(range(168, 172))

lcp_nodes = []
dec_nodes = []

for n in nodes:
    if n["status"] != "active":
        continue

    if n["statute"] == "LCP214":
        m = re.match(r"^LCP214:art\.(\d+)", n["id"])
        if m and int(m.group(1)) in TARGET_LCP214:
            lcp_nodes.append(f"[{n['id']}] {n['text']}")

    elif n["statute"] == "DEC12955":
        if re.search(
            r"\bcrédito\s+presumido\b|\bprodutor\s+rural\b|\btransportador\s+autônomo\b|\bart\.?\s*(?:168|169|170|171)\b",
            n["text"],
            re.IGNORECASE,
        ):
            dec_nodes.append(f"[{n['id']}] {n['text']}")

out_lcp = Path("data/ast_json/lcp214_credito_presumido.txt")
out_lcp.write_text("\n".join(lcp_nodes), encoding="utf-8")

out_dec = Path("data/ast_json/dec12955_credito_presumido_refs.txt")
out_dec.write_text("\n".join(dec_nodes), encoding="utf-8")

print(f"Extraídos {len(lcp_nodes)} dispositivos da LC 214 (arts. 47-56 e 168-171) -> {out_lcp}")
print(f"Extraídos {len(dec_nodes)} dispositivos correlatos do Decreto 12.955 -> {out_dec}")