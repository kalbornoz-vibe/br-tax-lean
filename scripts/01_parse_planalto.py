import argparse
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from planalto_parser import AST_DIR, NODES_DIR, STATUTES, extract_candidates, fetch, parse_statute


def _parse(item):
    return item[0], parse_statute(*item)


def main():
    ap = argparse.ArgumentParser(description="Gera data/ast_json/nodes/<norma>.json a partir dos snapshots do Planalto.")
    ap.add_argument("--refresh", action="store_true", help="baixa de novo todos os textos e atualiza o manifesto")
    ap.add_argument("--refresh-codes", nargs="*", default=[], help="baixa de novo só estas normas")
    ap.add_argument("--candidatos", action="store_true", help="refaz também candidates.json (triagem da Etapa 1) para o registro inteiro")
    args = ap.parse_args()

    NODES_DIR.mkdir(parents=True, exist_ok=True)
    itens = [(c, fetch(c, refresh=args.refresh or c in args.refresh_codes)) for c in STATUTES]
    all_nodes = []
    with ProcessPoolExecutor(8) as ex:
        for code, nodes in ex.map(_parse, itens, chunksize=4):
            # `seq` identifica o nó mesmo quando o ID se repete (redação anterior `superseded` e atual `active`)
            for n in nodes:
                n["seq"] = len(all_nodes)
                all_nodes.append(n)
            (NODES_DIR / f"{code}.json").write_text(
                "[\n" + ",\n".join(json.dumps(n, ensure_ascii=False) for n in nodes) + "\n]\n", encoding="utf-8", newline="\n"
            )
    print(f"{len(itens)} normas; " + ", ".join(f"{k}={v}" for k, v in Counter(n["status"] for n in all_nodes).items()))
    print("tipos: " + ", ".join(f"{k}={v}" for k, v in Counter(n["type"] for n in all_nodes).items()))

    if not args.candidatos:
        return
    candidates = extract_candidates(all_nodes)
    (AST_DIR / "candidates.json").write_text(
        "[\n" + ",\n".join(json.dumps(c, ensure_ascii=False) for c in candidates) + "\n]\n", encoding="utf-8", newline="\n"
    )
    print(f"{len(all_nodes)} nós e {len(candidates)} candidatos em {AST_DIR}")


if __name__ == "__main__":
    main()
