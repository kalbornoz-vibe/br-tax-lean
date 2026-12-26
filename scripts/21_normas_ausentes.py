"""Normas citadas por dispositivos ativos ou por notas de alteração que não estão no registro:
`data/corpus/normas_ausentes.json`, ordenadas por ano e frequência."""

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from planalto_parser import STATUTES, load_nodes

RE_NORMA = re.compile(
    r"(Lei\s+Complementar|Lei|Decreto-Lei|Decreto|Medida\s+Provisória|MPV?|Lcp)\s+n[º°o.]*\s*(\d[\d.]*\d)(-\d+)?\s*,?\s*(?:de\s+)?"
    r"(?:\d{1,2}[º°o]?\s*(?:de\s+\w+\s+de\s+|\.\d{1,2}\.))?((?:19|20)\d{2})", re.IGNORECASE)
TIPO = {"lei complementar": "LC", "lcp": "LC", "lei": "LEI", "decreto-lei": "DEL", "decreto": "DEC", "medida provisória": "MP", "mp": "MP", "mpv": "MP"}


def main():
    tem = set(STATUTES) | {c.replace("LCP", "LC") for c in STATUTES} | {"LEI5172"}
    cit, notas, ex, ano = Counter(), Counter(), defaultdict(list), {}
    for n in load_nodes():
        if n["status"] != "active":
            continue
        for m in RE_NORMA.finditer(n["text"]):
            cod = TIPO[re.sub(r"\s+", " ", m.group(1).lower())] + m.group(2).replace(".", "") + (m.group(3) or "")
            if cod in tem or cod.split("-")[0] in tem:
                continue
            cit[cod] += 1
            ano[cod] = int(m.group(4))
            notas[cod] += any(m.group(0) in x for x in n["notes"])
            if len(ex[cod]) < 4:
                ex[cod].append(n["id"])
    ind = json.loads(Path("data/corpus/indice_planalto.json").read_text(encoding="utf-8"))
    ind = ind if isinstance(ind, list) else list(ind.values())
    ementa = {str(r.get("codigo") or r.get("cod")): r.get("ementa", "") for r in ind if isinstance(r, dict)}
    out = [{"norma": c, "ano": ano[c], "citacoes": k, "em_notas": notas[c], "ementa": ementa.get(c, ""), "exemplos": ex[c]}
           for c, k in cit.items()]
    out.sort(key=lambda r: (-r["ano"], -r["citacoes"]))
    Path("data/corpus/normas_ausentes.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    print(len(out), "normas ausentes;", sum(r["ano"] >= 2023 for r in out), "de 2023 em diante")


if __name__ == "__main__":
    main()
