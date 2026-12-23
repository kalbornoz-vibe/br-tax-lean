"""Vigência (início e fim de produção de efeitos) dos dispositivos que a LC 214 altera ou revoga.

Gera `data/ast_json/vigencia.json`: uma entrada por nó (`seq` do registro) das normas alteradas
ou revogadas pela LC 214 que estão no corpus (LC 87, LC 116, LC 24, LC 160, LC 192, DL 406 e Leis
9.718, 10.637 e 10.833), com:
- `inicio`: data a partir da qual a redação produz efeitos, quando a redação veio da LC 214 (artigo
  alterador dos arts. 499 a 541, datado pelo art. 544); `null` quando é anterior a 2026;
- `fim`: último dia de efeitos, quando revogado pelo art. 542 (a partir de 2027) ou 543 (2033);
- `fonte_inicio` / `fonte_fim`: IDs dos dispositivos da LC 214 que sustentam a data;
- `conferir`: motivos para revisão manual (revogação parcial, redação superada sem data etc.).

As regras dos arts. 542 a 544 estão transcritas abaixo com o ID de origem, em vez de inferidas por
regex, para que a revisão jurídica confira cada uma contra o texto.
"""

import json
import re
from collections import defaultdict
from datetime import date, timedelta
from pathlib import Path

AST_DIR = Path("data/ast_json")

# LC 214, art. 544: artigos da própria LC 214 com início de efeitos diferente da regra geral (inciso VI).
# `parcial` marca artigos que o inciso só alcança em parte (caput, §§ específicos).
EFEITOS_544 = [
    ("LCP214:art.544:inc.I", "2025-05-01", [*range(537, 541)], {}),
    ("LCP214:art.544:inc.II", "2025-01-01", [35, 58, 60, 62, 266, 317, 403, *range(480, 485), 516, 541],
     {58: "caput", 60: "§ 3º"}),
    ("LCP214:art.544:inc.III", "2027-01-01",
     [*range(168, 172), *range(309, 316), 444, 450, 461, 462, 467, 499, 500, 502, *range(504, 508),
      *range(509, 516), 517, *range(519, 535), 542],
     {450: "exceto §§ 1º e 5º"}),
    ("LCP214:art.544:inc.IV", "2029-01-01", [446, 447, 449, 450, 464, 465, 474], {450: "só §§ 1º e 5º"}),
    ("LCP214:art.544:inc.V", "2033-01-01", [518, 543], {}),
]
EFEITO_GERAL = ("LCP214:art.544:inc.VI", "2026-01-01")

# LC 214, art. 543: revogações a partir de 1º/1/2033 (último dia de efeitos: 31/12/2032).
# `None` = norma inteira.
REVOGA_543 = {
    "DEL406": ("LCP214:art.543:inc.I", None),
    "LC24": ("LCP214:art.543:inc.II", [*range(1, 13), 14, 15]),
    "LC87": ("LCP214:art.543:inc.III", None),
    "LC116": ("LCP214:art.543:inc.IV", None),
    "LC160": ("LCP214:art.543:inc.VI", None),
    "LC192": ("LCP214:art.543:inc.VII", None),
}

# LC 214, art. 542: revogações a partir de 1º/1/2027 (último dia de efeitos: 31/12/2026), só das
# leis do corpus. Artigos com sufixo entram pelo número-base (`8-B` -> 8) dentro do intervalo; o
# terceiro campo, quando presente, restringe a revogação a um dispositivo do artigo.
REVOGA_542 = {
    "LEI9718": [("LCP214:art.542:inc.X", [*range(2, 9)], None)],
    "LEI10637": [
        ("LCP214:art.542:inc.XVIII:al.a", [*range(1, 6)], None),
        ("LCP214:art.542:inc.XVIII:al.b", [7, 8], None),
        ("LCP214:art.542:inc.XVIII:al.c", [10, 11, 12], None),
        ("LCP214:art.542:inc.XVIII:al.d", [32], None),
        ("LCP214:art.542:inc.XVIII:al.e", [47], None),
    ],
    "LEI10833": [
        ("LCP214:art.542:inc.XXI:al.a", [*range(1, 17)], None),
        ("LCP214:art.542:inc.XXI:al.b", [25], None),
        ("LCP214:art.542:inc.XXI:al.c", [31], "art.31:par.1"),
        ("LCP214:art.542:inc.XXI:al.d", [49, 50], None),
        ("LCP214:art.542:inc.XXI:al.e", [52], None),
        ("LCP214:art.542:inc.XXI:al.f", [55], None),
        ("LCP214:art.542:inc.XXI:al.g", [57, 58], None),
        ("LCP214:art.542:inc.XXI:al.h", [91], None),
    ],
}

# Cabeçalho do artigo alterador (arts. 499 a 541) -> código da norma no corpus
ALTERADA = [
    (r"Lei Complementar nº 87\b", "LC87"),
    (r"Lei Complementar nº 116\b", "LC116"),
    (r"Lei nº 9\.718\b", "LEI9718"),
    (r"Lei nº 10\.637\b", "LEI10637"),
    (r"Lei nº 10\.833\b", "LEI10833"),
]

TARGETS = {"LC87", "LC116", "LC24", "LC160", "LC192", "DEL406", "LEI9718", "LEI10637", "LEI10833"}

RE_LC214_NOTE = re.compile(r"\((?:Incluíd[oa]|Redação dada|Acrescid[oa])[^()]*Complementar nº 214", re.IGNORECASE)


def efeito_lc214(art: int):
    for src, data, arts, parcial in EFEITOS_544:
        if art in arts:
            return data, src, parcial.get(art)
    return EFEITO_GERAL[1], EFEITO_GERAL[0], None


def art_base(node_id: str):
    m = re.match(r"^[A-Z0-9]+:art\.(\d+)", node_id)
    return int(m.group(1)) if m else None


def main():
    nodes = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))

    # Blocos citados nos artigos alteradores: (norma alterada, caminho do dispositivo) -> artigo alterador
    alterador_de = {}
    for n in nodes:
        m = re.match(r"^LCP214:art\.(\d+)$", n["id"])
        if m and 499 <= int(m.group(1)) <= 541 and n["status"] == "active":
            for pat, code in ALTERADA:
                if re.search(pat, n["text"]):
                    alterador_de[int(m.group(1))] = code
    citado = {}
    for n in nodes:
        m = re.match(r"^LCP214:art\.(\d+):q\d+\.(art\..+)$", n["id"])
        if m and int(m.group(1)) in alterador_de:
            citado.setdefault((alterador_de[int(m.group(1))], m.group(2)), int(m.group(1)))

    out = []
    por_id = defaultdict(list)
    for n in nodes:
        if n["statute"] not in TARGETS:
            continue
        st, path = n["statute"], n["id"].split(":", 1)[1]
        e = {"seq": n["seq"], "id": n["id"], "status": n["status"], "inicio": None, "fim": None,
             "fonte_inicio": None, "fonte_fim": None, "conferir": []}

        if n["status"] == "active" and RE_LC214_NOTE.search(n["text"]):
            art = citado.get((st, path))
            if art is None:
                # o bloco citado pode trazer só o artigo; tenta pelo artigo do dispositivo
                art = citado.get((st, path.split(":")[0]))
            if art is None:
                e["conferir"].append("nota cita a LC 214, mas o bloco alterador não foi localizado")
            else:
                data, src, parcial = efeito_lc214(art)
                e["inicio"], e["fonte_inicio"] = data, f"LCP214:art.{art} + {src}"
                if parcial:
                    e["conferir"].append(f"art. {art} da LC 214 só parcialmente no inciso: {parcial}")

        base = art_base(n["id"])
        if st in REVOGA_543:
            src, arts = REVOGA_543[st]
            if arts is None or base in arts:
                e["fim"], e["fonte_fim"] = "2032-12-31", src
        for src, arts, so in REVOGA_542.get(st, []):
            if base in arts and (so is None or path == so or path.startswith(so + ":")):
                e["fim"], e["fonte_fim"] = "2026-12-31", src

        out.append(e)
        por_id[n["id"]].append(e)

    # Redação superada: termina quando começa a redação ativa de mesmo ID, se esta for datada
    for entries in por_id.values():
        ativos = [x for x in entries if x["status"] == "active"]
        for x in entries:
            if x["status"] != "superseded":
                continue
            datados = [a for a in ativos if a["inicio"]]
            if datados:
                vespera = date.fromisoformat(datados[0]["inicio"]) - timedelta(days=1)
                x["fim"], x["fonte_fim"] = vespera.isoformat(), f"substituída ({datados[0]['fonte_inicio']})"
            elif ativos:
                x["conferir"].append("redação superada sem data de substituição no corpus")

    (AST_DIR / "vigencia.json").write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
    datados = sum(1 for x in out if x["inicio"] or x["fim"])
    print(f"vigencia.json: {len(out)} nós de {len(TARGETS)} normas; {datados} com data; "
          f"{sum(1 for x in out if x['conferir'])} marcados para conferência")


if __name__ == "__main__":
    main()
