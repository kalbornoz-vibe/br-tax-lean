import importlib.util
import json
import os

from conftest import ROOT

spec = importlib.util.spec_from_file_location("rastreabilidade", ROOT / "scripts/15_rastreabilidade.py")
rastreabilidade = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rastreabilidade)


def test_textos_citados_nao_mudaram(nodes):
    """Um dispositivo citado por modelo que mudou ou sumiu do registro exige revisão do modelo."""
    os.chdir(ROOT)
    fixado = json.loads((ROOT / "data/ast_json/rastreabilidade.json").read_text(encoding="utf-8"))
    atual = rastreabilidade.tabela(nodes)
    mudou = {k: v["citado_em"] for k, v in fixado.items() if k in atual and atual[k]["hash"] != v["hash"]}
    sumiu = {k: v["citado_em"] for k, v in fixado.items() if v["status"] != "ausente" and atual.get(k, {}).get("status") == "ausente"}
    assert not mudou, f"texto alterado: {mudou}"
    assert not sumiu, f"dispositivo ausente do registro: {sumiu}"


def test_tabela_atualizada():
    """Toda citação nova precisa entrar na tabela (rodar scripts/15_rastreabilidade.py)."""
    os.chdir(ROOT)
    fixado = json.loads((ROOT / "data/ast_json/rastreabilidade.json").read_text(encoding="utf-8"))
    assert set(rastreabilidade.citacoes()) <= set(fixado)
