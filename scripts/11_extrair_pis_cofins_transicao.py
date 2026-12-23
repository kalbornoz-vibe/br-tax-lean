import json
import re
from pathlib import Path

AST_DIR = Path("data/ast_json")

# As Leis 9.718, 10.637 e 10.833 são baixadas e parseadas por 01_parse_planalto.py (planalto_parser.STATUTES).
PIS_COFINS_LAWS = {"LEI9718", "LEI10637", "LEI10833"}


def main():
    existing = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))
    pc_nodes = [n for n in existing if n["statute"] in PIS_COFINS_LAWS and n["status"] == "active"]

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