def test_cada_anexo_tem_id_proprio(ativos):
    """Depois do primeiro anexo, os seguintes caíam todos em `anexo.I` (tabelas do Simples, Anexo XVII da LC 214)."""
    for a in ("I", "II", "III", "IV", "V"):
        assert f"LC123:anexo.{a}" in ativos and f"LC155:anexo.{a}" in ativos
    assert "LCP214:anexo.XVII" in ativos and "MP1399:anexo.VI" in ativos


def test_sinal_de_menor_nao_apaga_texto(ativos):
    """`&lt;= 55` era lido como abertura de tag, e as faixas até a seguinte `>` sumiam."""
    assert any(i.startswith("MP1399:anexo.II:lin.") and n["text"].startswith("<= 55") for i, ns in ativos.items() for n in ns)


def test_linha_so_com_codigos_ncm(ativos):
    textos = [n["text"] for i, ns in ativos.items() if i.startswith("LCP214:anexo.XVII:") for n in ns]
    assert "2401; 2402; 2403; 2404" in textos and "2203; 2204; 2205; 2206; 2208" in textos
