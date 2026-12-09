import json
from collections import Counter

data = json.load(open("data/ast_json/triage_progress.json", encoding="utf-8"))["faults"]
tax_faults = [f for f in data if not f["source_id"].startswith("ADCT")]

print("Total de achados (sem ADCT):", len(tax_faults))
print("Por norma:", Counter(f["source_id"].split(":")[0] for f in tax_faults))
print("Por categoria:", Counter(f["fault_category"] for f in tax_faults))

lines = ["# Relatório Stage 1 — Auditoria Formal Tributária\n"]
for f in tax_faults:
    src = f["source_id"]
    cat = f["fault_category"]
    tgt = f.get("resolved_target_id", "")
    exp = f["explanation_pt"]
    lines.append(f"- **{src}** (`{cat}` -> `{tgt}`): {exp}")

with open("docs/relatorio_stage1.md", "w", encoding="utf-8") as out:
    out.write("\n".join(lines))

print("\nArquivo docs/relatorio_stage1.md gerado com sucesso!")
