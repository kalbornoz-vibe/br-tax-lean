"""Índice de vigência do corpus inteiro: `data/corpus/vigencia_normas.json`.

Complementa `12_vigencia.py` (que data os efeitos da LC 214 dispositivo a dispositivo). Por norma, reúne:
- `situacao`: para medidas provisórias, o que o índice oficial informa (convertida, vigência encerrada, em tramitação);
- `clausulas`: dispositivos ativos que fixam entrada em vigor, produção de efeitos, termo final ou revogação;
- `futuros`: dispositivos ativos que mencionam datas ou exercícios de 2026 a 2033.
Só regex; a interpretação das cláusulas fica com quem lê.
"""

import json
import re
from pathlib import Path

from planalto_parser import load_nodes

RE_CLAUSULA = re.compile(
    r"entra(?:rá|m|rão)?\s+em\s+vigor|produz(?:indo|em|irá|irão|ir)?\s+(?:seus\s+)?efeitos|ficam?\s+revogad|vigorar[áã]|"
    r"até\s+(?:o\s+)?(?:dia\s+)?31\s+de\s+dezembro\s+de\s+20[2-4]\d|vig[êe]ncia\s+até", re.IGNORECASE)
RE_FUTURO = re.compile(r"\b(?:202[6-9]|203[0-3])\b")


def main():
    corpus = json.loads(Path("data/corpus/corpus.json").read_text(encoding="utf-8"))
    out = {}
    for n in load_nodes():
        if n["status"] != "active":
            continue
        cod = n["statute"]
        e = out.setdefault(cod, {"clausulas": [], "futuros": []})
        sem_notas = re.sub(r"\([^()]*\)", "", n["text"])
        if RE_CLAUSULA.search(sem_notas):
            e["clausulas"].append({"id": n["id"], "texto": n["text"][:600]})
        elif RE_FUTURO.search(sem_notas):
            e["futuros"].append(n["id"])
    for cod, m in corpus.items():
        if cod.startswith("MP"):
            t = m["ementa"] or ""
            s = re.search(r"(Convertida[^.]{0,60}|Vig[êe]ncia encerrada[^.]{0,40}|Sem efic[áa]cia[^.]{0,40}|Rejeitada[^.]{0,40}|Revogada[^.]{0,40})", t, re.I)
            out.setdefault(cod, {"clausulas": [], "futuros": []})["situacao"] = s.group(1) if s else "sem nota de encerramento no índice oficial"
    Path("data/corpus/vigencia_normas.json").write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"{len(out)} estatutos; {sum(len(v['clausulas']) for v in out.values())} cláusulas de vigência; "
          f"{sum(len(v['futuros']) for v in out.values())} dispositivos com datas de 2026 a 2033")
    print({c: v["situacao"] for c, v in out.items() if "situacao" in v})


if __name__ == "__main__":
    main()
