import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

# Arts. 29 (restituição de pagamento a maior), 36 (disposições gerais de extinção/recolhimento) e 45 (saldo a recuperar)
TARGET_LCP214 = {29, 36, 45}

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
            r"\bsaldo\s+a\s+recuperar\b|\bpagamento\s+a\s+maior\b|\bart\.?\s*(?:29|36|45)\b",
            n["text"],
            re.IGNORECASE,
        ):
            dec_nodes.append(f"[{n['id']}] {n['text']}")

out_lcp = Path("data/ast_json/lcp214_arts_29_36_45.txt")
out_lcp.write_text("\n".join(lcp_nodes), encoding="utf-8")

out_dec = Path("data/ast_json/dec12955_saldo_recuperar_refs.txt")
out_dec.write_text("\n".join(dec_nodes), encoding="utf-8")

print(f"Extraídos {len(lcp_nodes)} dispositivos da LC 214 (arts. 29, 36 e 45) -> {out_lcp}")
print(f"Extraídos {len(dec_nodes)} dispositivos correlatos do Decreto 12.955 -> {out_dec}")
