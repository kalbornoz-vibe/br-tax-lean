import json
import re
from pathlib import Path

from planalto_parser import load_nodes

AST_DIR = Path("data/ast_json")

def main():
    nodes = load_nodes()
    candidates = json.loads((AST_DIR / "candidates.json").read_text(encoding="utf-8"))

    statute_status = {}
    for n in nodes:
        if statute_status.get(n["id"]) != "active":
            statute_status[n["id"]] = n["status"]

    # Remissão a artigo com a norma nomeada: resolvida por 13_grafo_remissoes.py. Aqui só as internas
    # ("art. 5º" sem norma, ou "desta Lei"), contra a própria norma. A versão anterior aceitava o artigo se
    # ele existisse em qualquer norma, o que deixa de filtrar com centenas de normas no registro.
    re_art = re.compile(r"\bart(?:s|igo|igos)?\.?\s*(\d{1,3}(?:\.\d{3})+|\d+)\s?[º°]?(-[A-Z])?(?P<resto>.{0,60})", re.IGNORECASE)
    re_externa = re.compile(r"^[^.;]*?\b(?:da|do|das|dos)\s+(?:referid[ao]\s+|mesm[ao]\s+|citad[ao]\s+)?(?:Lei|Decreto|Medida|Constitui|C[óo]digo|Ato|Emenda|Conven|Tratado|CTN|ADCT|Regulamento)", re.IGNORECASE)

    suspicious = []
    for c in candidates:
        if c["flag_type"] in ("duplicate_numbering", "unclosed_parenthesis"):
            suspicious.append(c)
            continue
        statute = c["source_id"].split(":")[0]
        text = re.sub(r"\([^()]*\)", "", c["text"])
        quebrada = False
        if ":q" not in c["source_id"]:  # texto citado de outra norma: "art. N" é da norma alterada
            for m in re_art.finditer(text):
                if re_externa.match(m.group("resto")):
                    continue
                st = statute_status.get(f"{statute}:art.{m.group(1).replace('.', '')}{(m.group(2) or '').upper()}")
                quebrada = quebrada or st in ("revoked", "vetoed", None)
        relativa = re.search(r"\b(?:parágrafo\s+anterior|inciso\s+anterior|alínea\s+anterior)\b", text, re.IGNORECASE)
        if quebrada or relativa:
            suspicious.append(c)

    out_path = AST_DIR / "suspicious_candidates.json"
    out_path.write_text("[\n" + ",\n".join(json.dumps(c, ensure_ascii=False) for c in suspicious) + "\n]\n", encoding="utf-8")
    print(f"Filtered {len(candidates)} -> {len(suspicious)} high-signal candidates in {out_path}")

if __name__ == "__main__":
    main()

