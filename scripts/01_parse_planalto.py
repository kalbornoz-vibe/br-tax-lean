import argparse
import json
from collections import Counter

from planalto_parser import AST_DIR, STATUTES, extract_candidates, fetch, parse_statute


def main():
    ap = argparse.ArgumentParser(description="Gera data/ast_json/all_nodes.json a partir dos snapshots do Planalto.")
    ap.add_argument("--refresh", action="store_true", help="baixa de novo todos os textos e atualiza o manifesto")
    args = ap.parse_args()

    print("Starting Planalto statutory parser...")
    AST_DIR.mkdir(parents=True, exist_ok=True)
    all_nodes = []
    for code in STATUTES:
        path = fetch(code, refresh=args.refresh)
        nodes = parse_statute(code, path)
        by_status = Counter((n["statute"], n["status"]) for n in nodes)
        print(f"Parsed {code}: " + ", ".join(f"{st}/{s}={c}" for (st, s), c in sorted(by_status.items())))
        all_nodes.extend(nodes)

    # `seq` identifica o nó mesmo quando o ID se repete (redação anterior `superseded` e atual `active`)
    for seq, n in enumerate(all_nodes):
        n["seq"] = seq

    (AST_DIR / "all_nodes.json").write_text(
        json.dumps(all_nodes, ensure_ascii=False, indent=2), encoding="utf-8"
    )

    candidates = extract_candidates(all_nodes)
    (AST_DIR / "candidates.json").write_text(
        json.dumps(candidates, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    print(f"Saved {len(all_nodes)} nodes and {len(candidates)} candidate checks to {AST_DIR}")


if __name__ == "__main__":
    main()
