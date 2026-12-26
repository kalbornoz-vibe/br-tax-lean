import os
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from planalto_parser import load_nodes  # noqa: E402


@pytest.fixture(scope="session")
def nodes():
    os.chdir(ROOT)
    return load_nodes()


@pytest.fixture(scope="session")
def ativos(nodes):
    por_id = {}
    for n in nodes:
        if n["status"] == "active":
            por_id.setdefault(n["id"], []).append(n)
    return por_id
