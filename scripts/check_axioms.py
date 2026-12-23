"""Falha se algum teorema de BrTaxChecks usa `sorry` ou axioma fora do núcleo.

Roda a partir de `lean/` (CI) ou da raiz do repositório: `python scripts/check_axioms.py`.
"""

import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"


def main() -> int:
    # `sorry` fora de comentários (a checagem de axiomas também pega, mas aqui o erro aponta a linha)
    hits = []
    for f in sorted((LEAN_DIR / "BrTaxChecks").glob("*.lean")):
        code = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), f.read_text(encoding="utf-8"), flags=re.S)
        for i, line in enumerate(code.splitlines(), 1):
            if re.search(r"\bsorry\b", line.split("--", 1)[0]):
                hits.append(f"{f.name}:{i}")
    if hits:
        print("sorry encontrado:", ", ".join(hits))
        return 1

    result = subprocess.run(
        ["lake", "env", "lean", "AxiomCheck.lean"], cwd=LEAN_DIR, capture_output=True, text=True, encoding="utf-8"
    )
    print(result.stdout + result.stderr)
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())
