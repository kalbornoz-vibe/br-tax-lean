"""Rastreabilidade entre os modelos e o texto legal.

Coleta os IDs de dispositivo citados entre crases nos módulos Lean (`lean/BrTaxChecks/*.lean`),
procura cada um no registro e fixa o hash do texto ativo.
Gera:
- `data/ast_json/rastreabilidade.json`: ID -> hash, status e arquivos que o citam;
- `lean/BrTaxChecks/Certificates.lean`: a mesma tabela como dado Lean (`fontes`), para consulta.

`tests/test_rastreabilidade.py` recalcula a tabela a partir do registro e falha se um ID citado sumiu
ou se o texto mudou: depois de atualizar um snapshot do Planalto, a falha lista os modelos que
precisam ser revistos.
"""

import hashlib
import json
import re
from pathlib import Path

from planalto_parser import ANEXOS, STATUTES, load_nodes

AST_DIR = Path("data/ast_json")
LEAN_DIR = Path("lean/BrTaxChecks")

# Qualquer estatuto do registro (inclui ADCT, RIR, RPS e `X-ANEXO`), com artigo ou anexo.
PREFIXOS = sorted(set(STATUTES) | set(ANEXOS.values()) | {"ADCT"} | {f"{c}-ANEXO" for c in STATUTES}, key=len, reverse=True)
RE_ID = re.compile(r"`((?:" + "|".join(map(re.escape, PREFIXOS)) + r"):(?:art|anexo)\.[0-9A-Za-z.\-:]+?)`")


def hash_texto(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def citacoes() -> dict:
    citado = {}
    arquivos = sorted(LEAN_DIR.glob("*.lean"))
    for f in arquivos:
        if f.name == "Certificates.lean":
            continue
        for m in RE_ID.finditer(f.read_text(encoding="utf-8")):
            citado.setdefault(m.group(1).rstrip(".:"), set()).add(f.as_posix())
    return citado


def tabela(nodes: list) -> dict:
    ativos, outros = {}, {}
    for n in nodes:
        destino = ativos if n["status"] == "active" else outros
        destino.setdefault(n["id"], []).append(n)
    out = {}
    for nid, fontes in sorted(citacoes().items()):
        ns = ativos.get(nid) or outros.get(nid) or []
        out[nid] = {
            "status": ns[0]["status"] if ns else "ausente",
            "versoes": len(ns),
            "hash": hash_texto("\n".join(n["text"] for n in ns)) if ns else None,
            "citado_em": sorted(fontes),
        }
    return out


def lean_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def main():
    nodes = load_nodes()
    t = tabela(nodes)
    (AST_DIR / "rastreabilidade.json").write_text(json.dumps(t, ensure_ascii=False, indent=2), encoding="utf-8")

    linhas = [
        "namespace BrTaxChecks.Certificates",
        "",
        "/-!",
        "Gerado por `scripts/15_rastreabilidade.py`; não editar à mão.",
        "",
        "Dispositivos citados nos modelos, com o hash do texto no registro",
        "(`data/ast_json/nodes/`). A conferência é feita por `tests/test_rastreabilidade.py`:",
        "se o texto de um dispositivo mudar num novo snapshot, o teste aponta os modelos que o citam.",
        "-/",
        "",
        "/-- (ID do dispositivo, status no registro, hash do texto). -/",
        "def fontes : List (String × String × String) := [",
    ]
    itens = [f'  ("{lean_escape(k)}", "{v["status"]}", "{v["hash"] or ""}")' for k, v in t.items()]
    linhas.append(",\n".join(itens))
    linhas += ["]", "", "end BrTaxChecks.Certificates", ""]
    (LEAN_DIR / "Certificates.lean").write_text("\n".join(linhas), encoding="utf-8")

    ausentes = [k for k, v in t.items() if v["status"] == "ausente"]
    print(f"{len(t)} dispositivos citados; {len(ausentes)} ausentes do registro: {ausentes[:20]}")


if __name__ == "__main__":
    main()
