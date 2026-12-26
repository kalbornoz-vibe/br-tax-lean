import re
from collections import Counter

import pytest

from planalto_parser import RE_ART, RE_CITATION_TAIL, RE_PAR, html_to_blocks


@pytest.mark.parametrize(
    "texto, numero, sufixo",
    [
        ("Art. 7º-A. Texto", "7", "A"),
        ("Art. 8 o -A. A alíquota mínima", "8", "A"),
        ("Art. 26-A Texto", "26", "A"),
        ("Art . 2º O IBS e a CBS", "2", None),
        ("Art. 1º - A União", "1", None),
        ("A rt. 109. No caso", "109", None),
    ],
)
def test_cabecalho_de_artigo(texto, numero, sufixo):
    """O sufixo vem depois do ordinal (`7º-A`); a regex antiga perdia o `-A` e gerava ID duplicado."""
    m = RE_ART.match(texto)
    assert m and (m.group(2), m.group(3)) == (numero, sufixo)


@pytest.mark.parametrize("texto, numero, sufixo", [("§ 1º-A Texto", "1", "A"), ("§ 5 o Para efeito", "5", None)])
def test_cabecalho_de_paragrafo(texto, numero, sufixo):
    m = RE_PAR.match(texto)
    assert m and (m.group(2), m.group(3)) == (numero, sufixo)


def test_remissao_nao_e_cabecalho():
    """`art. 1º da Lei nº ...` no início de um bloco (Decreto 12.955) é remissão, não artigo novo."""
    assert RE_ART.match("art. 1º a art. 4º da Lei nº 9.826") is None
    assert RE_CITATION_TAIL.match(RE_ART.match("Art. 3º da Lei Complementar nº 214").group(4))
    assert not RE_CITATION_TAIL.match(RE_ART.match("Art. 5º A lei disporá").group(4))


@pytest.mark.parametrize("art", ["104", "112", "133", "144", "162", "164", "173", "187"])
def test_ctn_artigos_presentes(ativos, art):
    """`<b><p></b>` e `</font></font>` no HTML do CTN faziam esses artigos sumirem do registro."""
    assert f"CTN:art.{art}" in ativos


@pytest.mark.parametrize("nid", ["LCP214:art.2", "LCP214:art.7-A", "LC116:art.8-A", "LC87:art.31-A", "LC116:art.8-B"])
def test_dispositivos_com_sufixo_ou_tags(ativos, nid):
    assert nid in ativos


def test_fronteira_cf_adct(ativos):
    """O título do ADCT aparece no índice da CF; a troca para ADCT só vale no título em maiúsculas."""
    assert ativos["CF88:art.1"][0]["text"].startswith("Art. 1º A República")
    assert "156-A" in ativos["ADCT:art.125"][0]["text"]
    assert not any("Justiça Militar" in n["text"] for nid, ns in ativos.items() if nid.startswith("ADCT:") for n in ns)


def test_status_validos(nodes):
    assert {n["status"] for n in nodes} <= {"active", "superseded", "revoked", "vetoed"}
    assert all(n["text"].strip() for n in nodes)


PRIMEIRAS = {"CTN", "CF88", "ADCT", "EC132", "LCP214", "DEC12955", "LEI9718", "LEI10637", "LEI10833", "LC87", "LC116", "LC160",
             "LC24", "DEL406", "LC192"}


def test_duplicatas_ativas(nodes):
    """Nas 14 primeiras normas eram 291 com o parser antigo e restam até 14. Nas demais, todo ID ativo
    repetido precisa estar marcado como `ambiguo`, para quem modela conferir qual redação vale."""
    c = Counter(n["id"] for n in nodes if n["status"] == "active" and n["type"] in {"artigo", "paragrafo", "inciso", "alinea"})
    dups = {k for k, v in c.items() if v > 1}
    assert len({d for d in dups if d.split(":")[0] in PRIMEIRAS}) <= 14
    assert not [d for d in dups if d.split(":")[0] in {"LC87", "LC116", "LC24", "LC192"}]
    assert all(n.get("ambiguo") for n in nodes if n["id"] in dups and n["status"] == "active")


def test_artigo_acima_de_mil():
    """`Art. 1.003` virava `art.1` e pendurava os parágrafos no artigo errado (RIR/2018)."""
    m = RE_ART.match("Art. 1.003. Serão aplicadas as seguintes penalidades")
    assert (m.group(2), m.group(4)[:5]) == ("1.003", "Serão")


def test_regulamento_anexo_tem_numeracao_propria(ativos):
    """O art. 1º do decreto e o art. 1º do regulamento anexo não podem colidir."""
    assert "aprovado o Regulamento" in ativos["DEC9580:art.1"][0]["text"]
    assert "RIR:art.1003" in ativos and "RPS:art.1" in ativos


def test_sem_mojibake(nodes):
    assert not [n["id"] for n in nodes if re.search("Ã[§£©¡³]|\ufffd", n["text"])]


def test_tabela_vira_linha():
    b = html_to_blocks("<table><tr><td>1ª Faixa</td><td>4,00%</td></tr></table><p>Art. 1º Texto</p>")
    assert [(x["text"], x["row"]) for x in b] == [("1ª Faixa | 4,00%", True), ("Art. 1º Texto", False)]


def test_revogado_com_nota_fora_do_risco():
    """`<strike>Art. 1º ...</strike> (Revogado pela ...)` sumia do registro (Lei 14.790)."""
    b = html_to_blocks("<p><strike>Art. 1º Esta Lei dispõe</strike> (Revogado pela Lei nº 1, de 2026)</p>")[0]
    assert b["struck"] and b["revogado"] and "Esta Lei dispõe" in b["text"]


def test_frase_cortada_fica_no_mesmo_no(ativos):
    assert "será cobrado à alíquota estadual" in ativos["ADCT:art.127"][0]["text"]


def test_alinea_sem_inciso(ativos):
    assert any(re.search(r":art\.\d+[^:]*:al\.a$", k) for k in ativos)


def test_remissao_a_paragrafo_nao_vira_paragrafo(ativos):
    """`§ 4º do art. 1º ...`, quebrado pelo HTML no Decreto 9.830, criava um segundo art. 10, § 4º."""
    assert len(ativos["DEC9830:art.10:par.4"]) == 1
    assert "necessidade e a adequação" in ativos["DEL4657:art.20:par.unico"][0]["text"]
