import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))

# Arts. 27 a 35 (Split Payment e Extinção do Crédito) + Art. 53 (Compensação/Ressarcimento) da LC 214/2025
TARGET_LCP214 = set(range(27, 36)) | {53}

lcp_nodes = []
dec_nodes = []

for n in nodes:
    if n["status"] != "active":
        continue

    if n["statute"] == "LCP214":
        m = re.match(r"^LCP214:art\.(\d+)", n["id"])
        if m and int(m.group(1)) in TARGET_LCP214:
            lcp_nodes.append(f"[{n['id']}] {n['text']}")

    # Inclui dispositivos do Decreto 12.955/2026 que mencionam split payment ou arts. 27-35 / 53 da LC 214
    elif n["statute"] == "DEC12955":
        if re.search(
            r"\bsplit\s+payment\b|\bart\.?\s*(?:27|28|29|30|31|32|33|34|35|53)\b",
            n["text"],
            re.IGNORECASE,
        ):
            dec_nodes.append(f"[{n['id']}] {n['text']}")

out_lcp = Path("data/ast_json/lcp214_split_payment.txt")
out_lcp.write_text("\n".join(lcp_nodes), encoding="utf-8")

out_dec = Path("data/ast_json/dec12955_split_payment_refs.txt")
out_dec.write_text("\n".join(dec_nodes), encoding="utf-8")

print(f"Extraídos {len(lcp_nodes)} dispositivos da LC 214 (arts. 27-35 e 53) -> {out_lcp}")
print(f"Extraídos {len(dec_nodes)} dispositivos correlatos do Decreto 12.955 -> {out_dec}")