import json
from collections import Counter
from pathlib import Path

AST_DIR = Path("data/ast_json")

progress = json.loads((AST_DIR / "triage_progress.json").read_text(encoding="utf-8"))
nodes = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))
candidates = json.loads((AST_DIR / "candidates.json").read_text(encoding="utf-8"))
suspicious = json.loads((AST_DIR / "suspicious_candidates.json").read_text(encoding="utf-8"))

faults = progress["faults"]
artifacts = progress.get("artifacts", [])
ativos = Counter(n["id"] for n in nodes if n["status"] == "active")
dups = sorted(k for k, v in ativos.items() if v > 1)


def milhar(x: int) -> str:
    return f"{x:,}".replace(",", ".")


def secao(titulo, itens):
    linhas = [f"## {titulo}\n"]
    if not itens:
        linhas.append("Nenhum.\n")
    for f in itens:
        tgt = f.get("resolved_target_id", "")
        linhas.append(f"- **{f['source_id']}** (`{f['fault_category']}` -> `{tgt}`): {f['explanation_pt']}")
    return linhas + [""]


lines = [
    "# Relatório da Etapa 1: auditoria formal (refeita com o parser corrigido)\n",
    "Este relatório substitui a versão anterior, que listava 101 \"defeitos\". A revisão do parser mostrou que",
    "quase todos eram artefatos da extração (ver seção final). Os números abaixo vêm do registro gerado por",
    "`scripts/01_parse_planalto.py` sobre os snapshots de `data/raw_manifest.json`.\n",
    "## Números\n",
    "| Etapa | Quantidade |",
    "|---|---:|",
    f"| Normas no corpus (CF/88 e ADCT contados à parte) | {len({n['statute'] for n in nodes})} |",
    f"| Nós no registro (todos os status) | {milhar(len(nodes))} |",
    f"| Nós ativos | {milhar(sum(ativos.values()))} |",
    f"| IDs ativos duplicados | {len(dups)} |",
    f"| Candidatos das regras determinísticas | {milhar(len(candidates))} |",
    f"| Candidatos após o pré-filtro | {len(suspicious)} |",
    f"| Triados pelo Haiku | {len(progress['done_ids'])} |",
    f"| Defeitos atribuídos ao texto legal | {len(faults)} |",
    f"| Artefatos de extração | {len(artifacts)} |",
    "",
    "Por categoria (defeitos): " + (", ".join(f"{k} {v}" for k, v in Counter(f["fault_category"] for f in faults).items()) or "nenhum"),
    "",
    "Os achados atribuídos ao texto legal são hipóteses do classificador e exigem conferência na fonte oficial.\n",
]
lines += secao("Defeitos atribuídos ao texto legal", faults)
CONFERIDOS = {
    "LC87:art.20:par.4": "Conferido no registro: `LC87:art.20:par.4` remete à \"forma do art. 28\" e `LC87:art.28` é \"Art. 28.(VETADO)\".",
}
for f in faults:
    if f["source_id"] in CONFERIDOS:
        lines.insert(len(lines) - 1, f"  - {CONFERIDOS[f['source_id']]}")
lines += secao("Artefatos de extração apontados pela triagem", artifacts)
lines += [
    "## IDs ativos duplicados que restam\n",
    ", ".join(f"`{d}`" for d in dups) or "Nenhum.",
    "",
    "## O que mudou em relação à versão anterior (101 achados)\n",
    "Dos 101 achados antigos (CTN 40, LC 214 40, Decreto 12.955 21), conferidos contra o registro novo:\n",
    "| Achado antigo | Qtde | Situação no registro novo |",
    "|---|---:|---|",
    "| `duplicate_numbering` com destino indicado diferente da origem (ex.: `CTN:art.161:par.1` → `art.162`, `LCP214:art.7` → `art.7-A`) | 56 | ID deixou de ser duplicado e o destino indicado existe |",
    "| `duplicate_numbering` com destino igual à origem | 38 | ID deixou de ser duplicado |",
    "| `duplicate_numbering` que persiste | 2 | continua duplicado (listado acima) |",
    "| `dead_or_revoked_reference` (`LCP214:art.517`) | 1 | o destino era o bloco parcial citado da LC 123, não a LC 123 |",
    "| `unclosed_parenthesis` | 4 | texto ainda desbalanceado; reclassificado pela triagem nova |",
    "",
    "Causas: (i) HTML malformado no CTN (`<b><p></b>`, `</font></font>`), que fazia o parser perder os",
    "cabeçalhos dos arts. 104, 112, 133, 144, 162, 164, 173 e 187 e pendurar os incisos no artigo anterior;",
    "(ii) regex que não capturava o sufixo depois do ordinal (`Art. 7º-A`, `§ 1º-A`, `Art. 8 o -A`);",
    "(iii) remissões no início de um bloco (`art. 1º da Lei nº ...`, no Decreto 12.955) lidas como cabeçalho.",
    "",
    "Além disso, a CF/88 inteira estava rotulada como ADCT (o título do ADCT aparece no índice), o que gerava",
    "206 IDs duplicados excluídos do relatório antigo. Os testes em `tests/test_parser.py` cobrem cada um",
    "desses casos.",
]

(Path("docs") / "relatorio_stage1.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"docs/relatorio_stage1.md: {len(faults)} defeitos, {len(artifacts)} artefatos, {len(dups)} IDs duplicados")
