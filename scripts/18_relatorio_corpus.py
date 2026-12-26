"""Gera `docs/corpus.md`: critério, normas incluídas por tema e o que ficou de fora."""

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from planalto_parser import STATUTES

C = Path("data/corpus")
corpus = json.loads((C / "corpus.json").read_text(encoding="utf-8"))
indice = json.loads((C / "indice_planalto.json").read_text(encoding="utf-8"))
qual = json.loads((C / "qualidade.json").read_text(encoding="utf-8"))
vig = json.loads((C / "vigencia_normas.json").read_text(encoding="utf-8"))
incl = set(STATUTES) | {"LC214", "LEI5172"}


def ementa(t):
    t = re.sub(r"^(?:\(PAC\)\s*)?(?:Exposição de [Mm]otivos\s*)?(?:Prorrogação (?:parcial )?de prazo\s*)?Publicad[oa] n[oa] [^A-ZÀ-Ú]*(?:DOU|CLBR|DOFC)?[^A-ZÀ-Ú]*(?:de\s+)?[\d.º ]*", "", t or "")
    t = re.sub(r"^[\s\-–.()]*(?:[Ee]dição\s+(?:[Ee]xtra)(?:-\w)?|Ed\. [Ee]xtra|ed\. extra|suplemento)?[\s\-–.()]*", "", t)
    return t.strip().replace("|", "/")


def motivo(a):
    e = ementa(a["ementa"])
    if a["tipo"] == "MP":
        if re.search(r"Convertida", a["ementa"]):
            return "MP convertida em lei (a lei de conversão é a fonte)"
        if re.search(r"encerrada|Rejeitada|Revogada|Sem efic", a["ementa"], re.I) or a["ano"] < 2026:
            return "MP reeditada, rejeitada ou sem eficácia"
    if a["tipo"] == "EC":
        return "emenda já consolidada na CF/ADCT"
    if re.search(r"crédito (?:adicional|especial|suplementar|extraordin)|créditos adicionais|Orçamento|orçament", e, re.I):
        return "matéria orçamentária"
    if re.search(r"Promulga|Convenção|Acordo|Protocolo|Tratado", e):
        return "ato internacional (tratados não entram nesta etapa)"
    if re.match(r"\W*(?:Altera|D[áa] nova|Acresc|Modifica|Revoga|Prorroga|Inclui|Renumera|Retifica)", e):
        return "ato só alterador, já consolidado na norma alterada"
    if a["tipo"] == "DEC":
        return "decreto específico (alíquotas, produtos, empresas, prazos), não regulamento geral"
    if a["ano"] < 1964:
        return "anterior a 1964, sem citação relevante nos regulamentos vigentes"
    return "ementa com termo tributário, sem citação relevante nos regulamentos; não avaliada individualmente"


L = ["# Corpus da legislação tributária federal", "",
     "Gerado por `scripts/18_relatorio_corpus.py`; não editar à mão.", "",
     "## Critério", "",
     f"O universo são os quadros oficiais do Planalto: {len(indice)} atos, dos quais {sum(a['tributaria'] for a in indice)} têm termo "
     "tributário na ementa (`scripts/00_descobrir_corpus.py`). Entram no registro:", "",
     "1. a Constituição e o ADCT, inteiros;",
     "2. as leis complementares, leis, decretos-leis e medidas provisórias em vigor que instituem ou disciplinam tributo federal, "
     "benefício fiscal, processo tributário ou normas gerais;",
     "3. os decretos que regulamentam essas normas de modo geral (RIR, RIPI, Regulamento Aduaneiro, RIOF, RPS, ITR, PAF, CBS);",
     "4. as normas de direito privado que a legislação tributária usa como base (Lei das S.A., cooperativas, recuperação judicial).", "",
     "A seleção partiu das normas citadas nesses regulamentos, contadas por script, e das normas recentes do índice. "
     "**Não é a totalidade da legislação federal**: ver a última seção. Instruções normativas, soluções de consulta, "
     "jurisprudência, convênios e tratados não estão no registro.", "",
     f"**No registro:** {len(STATUTES)} normas, {sum(v['nos'] for v in qual.values())} nós "
     f"({sum(v['ativos'] for v in qual.values())} ativos).", ""]
temas = defaultdict(list)
for c in STATUTES:
    temas[corpus[c]["tema"] if c in corpus else "NUCLEO_REFORMA (primeiro grupo)"].append(c)
L += ["## Normas incluídas", ""]
for t in sorted(temas):
    L += [f"### {t} ({len(temas[t])})", "", "| Código | Ano | Ementa | Artigos | Última alteração anotada |", "|---|---|---|---:|---|"]
    for c in sorted(temas[t]):
        m = corpus.get(c, {})
        arts = sum(e["artigos"] for e in qual[c]["por_estatuto"].values())
        sit = vig.get(c, {}).get("situacao", "") if c.startswith("MP") and "encerrada" in vig.get(c, {}).get("situacao", "") else ""
        L.append(f"| [`{c}`]({STATUTES[c]}) | {m.get('ano') or ''} | {ementa(m.get('ementa'))[:170]}{' **' + sit + '**' if sit else ''} | {arts} | {m.get('ultima_alteracao') or ''} |")
    L.append("")
fora = [a for a in indice if a["tributaria"] and a["codigo"] not in incl]
cont = Counter(motivo(a) for a in fora)
L += ["## O que ficou de fora", "", f"Atos com termo tributário na ementa e fora do registro: {len(fora)}. A classificação é automática, pela ementa.", "",
      "| Motivo | Atos |", "|---|---:|"] + [f"| {k} | {v} |" for k, v in cont.most_common()] + [""]
rec = [a for a in fora if motivo(a).startswith("ementa com termo") and a["ano"] >= 2003 and a["tipo"] != "DEC"]
L += [f"Leis e leis complementares de 2003 em diante no grupo não avaliado individualmente ({len(rec)}), para conferência:", ""]
L += [f"- `{a['codigo']}`/{a['ano']}: {ementa(a['ementa'])[:150]}" for a in sorted(rec, key=lambda a: -a["ano"])]
Path("docs/corpus.md").write_text("\n".join(L) + "\n", encoding="utf-8")
print(cont, len(rec))
