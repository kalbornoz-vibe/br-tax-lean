"""Mede a qualidade da extração por norma e gera `data/corpus/qualidade.json`.

Por norma: artigos ativos, lacunas na sequência de artigos, IDs ativos duplicados, sinais de mojibake e
percentual do texto ativo do HTML que não virou nó (rubricas e notas de redação à parte).
"""

import json
import re
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from planalto_parser import NODES_DIR, RAW_DIR, RE_ART, RE_NOTE, RE_RUBRICA, STATUTES, TAG_VIRA_ESPACO, decode, html_to_blocks


def medir(code: str):
    nodes = json.loads((NODES_DIR / f"{code}.json").read_text(encoding="utf-8"))
    ativos = [n for n in nodes if n["status"] == "active"]
    nos = Counter(n["text"] for n in nodes)
    blocos = [b["text"] for b in html_to_blocks(decode((RAW_DIR / f"{code.lower()}.html").read_bytes()), code in TAG_VIRA_ESPACO) if not b["struck"]]
    # o preâmbulo (cabeçalho do site, ementa) vem antes do primeiro nó
    ini = next((i for i, t in enumerate(blocos) if t in nos and RE_ART.match(t)), len(blocos))
    corpo = [t for t in blocos[ini:] if not RE_RUBRICA.match(t) and not RE_NOTE.fullmatch(t) and re.search(r"\w{2}", t)]
    tudo = "\n".join(nos)  # continuações foram juntadas ao dispositivo, então busca por trecho
    perdido = [t for t in corpo if t not in nos and t not in tudo]
    out = {"nos": len(nodes), "ativos": len(ativos), "por_estatuto": {}}
    for st in sorted({n["statute"] for n in nodes}):
        num = {int(m.group(1)) for n in nodes if n["statute"] == st and (m := re.match(rf"{re.escape(st)}:art\.(\d+)(?:-[A-Z]+)?$", n["id"]))}
        dup = [k for k, v in Counter(n["id"] for n in ativos if n["statute"] == st).items() if v > 1]
        out["por_estatuto"][st] = {"artigos": len(num), "ultimo": max(num, default=0),
                                   "lacunas": sorted(set(range(1, max(num, default=0) + 1)) - num)[:40], "duplicados": dup[:40], "n_dup": len(dup)}
    out["mojibake"] = sum(bool(re.search("Ã[§£©¡³ªµ]|â€|\ufffd", n["text"])) for n in nodes)
    out["pct_nao_capturado"] = round(100 * sum(map(len, perdido)) / max(1, sum(map(len, corpo))), 2)
    out["amostra_nao_capturada"] = [t[:120] for t in sorted(perdido, key=len, reverse=True)[:4]]
    return code, out


def main():
    with ProcessPoolExecutor(8) as ex:
        q = dict(ex.map(medir, STATUTES, chunksize=4))
    Path("data/corpus/qualidade.json").write_text(json.dumps(q, ensure_ascii=False, indent=1), encoding="utf-8")
    est = [(s, e) for v in q.values() for s, e in v["por_estatuto"].items()]
    print(f"{len(q)} normas, {sum(v['nos'] for v in q.values())} nós, {sum(e['artigos'] for _, e in est)} artigos")
    print("sem artigos:", [c for c, v in q.items() if not any(e["artigos"] for e in v["por_estatuto"].values())])
    print("mojibake:", {c: v["mojibake"] for c, v in q.items() if v["mojibake"]})
    print("não capturado > 2%:", {c: v["pct_nao_capturado"] for c, v in q.items() if v["pct_nao_capturado"] > 2})
    print("lacunas:", {s: e["lacunas"][:12] for s, e in est if e["lacunas"]})
    print("duplicados:", {s: e["n_dup"] for s, e in est if e["n_dup"]})


if __name__ == "__main__":
    main()
