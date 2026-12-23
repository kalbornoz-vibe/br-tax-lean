import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))


@pytest.fixture(scope="session")
def nodes():
    return json.loads((ROOT / "data/ast_json/all_nodes.json").read_text(encoding="utf-8"))


@pytest.fixture(scope="session")
def ativos(nodes):
    por_id = {}
    for n in nodes:
        if n["status"] == "active":
            por_id.setdefault(n["id"], []).append(n)
    return por_id
