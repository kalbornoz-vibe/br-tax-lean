import json
import re
from pathlib import Path

AST_DIR = Path("data/ast_json")

def main():
    nodes = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))
    candidates = json.loads((AST_DIR / "candidates.json").read_text(encoding="utf-8"))

    # Map both statute-specific ("CTN:art.1") and global ("art.1") existence
    statute_status = {}
    any_statute_active = set()
    for n in nodes:
        if statute_status.get(n["id"]) != "active":
            statute_status[n["id"]] = n["status"]
        if n["status"] == "active":
            any_statute_active.add(n["id"].split(":", 1)[1])

    suspicious = []
    for c in candidates:
        if c["flag_type"] in ("duplicate_numbering", "unclosed_parenthesis"):
            suspicious.append(c)
            continue

        statute = c["source_id"].split(":")[0]
        text = c["text"]
        explicit_arts = re.findall(r"\bart(?:s|igo|igos)?\.?\s*(\d+(?:-[A-Z])?)[º°]?", text, re.IGNORECASE)
        # Only flag tricky relative references (skip routine "deste artigo" / "desta lei")
        has_tricky_relative = bool(re.search(r"\b(?:parágrafo\s+anterior|inciso\s+anterior|alínea\s+anterior)\b", text, re.IGNORECASE))

        broken_or_revoked = False
        for art_num in explicit_arts:
            local_id = f"{statute}:art.{art_num}"
            st = statute_status.get(local_id)
            # Flag only if explicitly revoked locally OR doesn't exist in ANY of the 5 loaded statutes
            if st == "revoked" or (st is None and f"art.{art_num}" not in any_statute_active):
                broken_or_revoked = True
                break

        if broken_or_revoked or has_tricky_relative:
            suspicious.append(c)

    out_path = AST_DIR / "suspicious_candidates.json"
    out_path.write_text(json.dumps(suspicious, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Filtered {len(candidates)} -> {len(suspicious)} high-signal candidates in {out_path}")

if __name__ == "__main__":
    main()

