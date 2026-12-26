"""Consulta ao registro.

  python scripts/consulta.py id LEI9249:art.10            # dispositivo e tudo o que está abaixo dele
  python scripts/consulta.py id LEI9249:art.10 --todas    # inclui redações superadas, revogadas e vetadas
  python scripts/consulta.py busca "valor de mercado" --em LEI9249 LEI9430 RIR --max 40
  python scripts/consulta.py busca "receita bruta" --tema IRPJ PIS_COFINS
  python scripts/consulta.py citam LEI9249:art.10         # quem remete ao dispositivo (grafo de remissões)
  python scripts/consulta.py norma LEI9249                # ementa, tema, vigência e sumário de artigos
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from planalto_parser import ANEXOS  # noqa: E402

DONO = {"ADCT": "CF88", **{v: k for k, v in ANEXOS.items()}}
NODES = ROOT / "data/ast_json/nodes"


def arquivo(st: str) -> Path:
    return NODES / f"{DONO.get(st, st.removesuffix('-ANEXO'))}.json"


def ler(f: Path) -> list:
    if not f.exists():
        sys.exit(f"{f.stem} não está no registro (ver docs/corpus.md).")
    return json.loads(f.read_text(encoding="utf-8"))


def mostrar(n):
    marca = "" if n["status"] == "active" else f" <{n['status']}>"
    print(f"[{n['id']}]{marca}{' <AMBÍGUO: há mais de um ativo com este ID>' if n.get('ambiguo') else ''} {n['text']}")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("modo", choices=["id", "busca", "citam", "norma"])
    ap.add_argument("alvo")
    ap.add_argument("--todas", action="store_true")
    ap.add_argument("--em", nargs="*")
    ap.add_argument("--tema", nargs="*")
    ap.add_argument("--max", type=int, default=60)
    a = ap.parse_args()
    corpus = json.loads((ROOT / "data/corpus/corpus.json").read_text(encoding="utf-8"))
    st = a.alvo.split(":")[0]

    if a.modo == "id":
        ns = [n for n in ler(arquivo(st)) if n["id"] == a.alvo or n["id"].startswith(a.alvo + ":")]
        for n in ns:
            if a.todas or n["status"] == "active":
                mostrar(n)
        if not any(n["status"] == "active" for n in ns):
            print("Nenhum nó ativo." + (" Há versões inativas: use --todas." if ns else " ID inexistente no registro."))
    elif a.modo == "busca":
        rx = re.compile(a.alvo, re.IGNORECASE)
        arqs = sorted({arquivo(c) for c in a.em}) if a.em else sorted(NODES.glob("*.json"))
        if a.tema:
            arqs = [f for f in arqs if corpus.get(f.stem, {}).get("tema") in a.tema]
        achados = [n for f in arqs for n in ler(f) if (a.todas or n["status"] == "active") and rx.search(n["text"])]
        for n in achados[: a.max]:
            mostrar({**n, "text": n["text"][:500]})
        print(f"--- {len(achados)} ocorrências" + (f"; mostradas {a.max}" if len(achados) > a.max else ""))
    elif a.modo == "citam":
        for r in ler(ROOT / "data/ast_json/remissoes.json"):
            d = f"{r['alvo_norma']}:{r['dispositivo']}"
            if d == a.alvo or d.startswith(a.alvo + ":"):
                print(f"[{r['origem']}] -> {d} ({r['resolucao']}, {r['alvo_status']}): {r['trecho']}")
        # Forma dos regulamentos, com a lei antes do artigo (`Lei nº 9.393, de 1996, art. 19, § 1º`), que o grafo
        # não resolve; o filtro é por norma e artigo. Remissão interna sem nome da norma pode escapar: use `busca`.
        m = re.match(r"(LEI|LCP|LC|DEL|DEC|MP)(\d+)(?:-(\d+))?:art\.(\d+)(?:-([A-Z]))?", a.alvo)
        if m:
            tipo = {"LEI": "Lei", "LC": "Lei Complementar", "LCP": "Lei Complementar", "DEL": "Decreto-Lei", "DEC": "Decreto",
                    "MP": "Medida Provisória"}[m.group(1)]
            num = r"\.?".join(re.findall(r"\d{1,3}", m.group(2)[::-1]))[::-1].replace("?.\\", "\\.?")
            suf = f"-{m.group(3)}" if m.group(3) else ""
            art = m.group(4) + r"\s*[ºo°]?" + (rf"\s*-\s*{m.group(5)}\b" if m.group(5) else r"(?!\d|\s*-\s*[A-Z]\b)")
            rx = re.compile(rf"{tipo}\s+n\s*[ºo°.]*\s*{num}{suf}\s*,\s*de\s+[^,;()]{{4,30}},\s*arts?\s*\.\s*{art}[^;)]{{0,60}}", re.IGNORECASE)
            for f in sorted(NODES.glob("*.json")):
                for n in ler(f):
                    x = n["status"] == "active" and rx.search(n["text"])
                    if x:
                        print(f"[{n['id']}] cita como base legal: {x.group(0)}")
    else:
        print(json.dumps(corpus.get(st, "norma do primeiro grupo ou regulamento anexo; ver scripts/planalto_parser.py"), ensure_ascii=False, indent=1))
        v = json.loads((ROOT / "data/corpus/vigencia_normas.json").read_text(encoding="utf-8")).get(st, {})
        for c in v.get("clausulas", []):
            print(f"  vigência [{c['id']}] {c['texto'][:300]}")
        for n in ler(arquivo(st)):
            if n["type"] == "artigo" and n["statute"] == st:
                print(f"  {n['id'].split(':', 1)[1]}{'' if n['status'] == 'active' else ' <' + n['status'] + '>'}: {n['text'][:110]}")


if __name__ == "__main__":
    main()
