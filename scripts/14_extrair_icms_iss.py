import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))
OUT_DIR = Path("data/ast_json/icms_iss")
OUT_DIR.mkdir(parents=True, exist_ok=True)

TRANSICAO_REGEX = (
    r"\bICMS\b|\bISS\b|Imposto sobre Serviços|Imposto sobre Operações Relativas à Circulação"
    r"|Lei Complementar nº (87|116|24|160|192)|Decreto-Lei nº 406"
    r"|benefícios? (fiscais|financeiro-fiscais)|saldos? credor(es)?|Fundo de Compensação"
)

OUTPUTS = {
    "lc87_nucleo.txt": [
        {
            "label": "LC 87/1996 (Arts. 2, 3, 4, 12, 13, 19, 20, 20-A, 21, 23, 24, 24-A, 25, 31-A, 32, 33)",
            "statute": "LC87",
            "arts": ["2", "3", "4", "12", "13", "19", "20", "20-A", "21", "23", "24", "24-A", "25", "31-A", "32", "33"],
        },
    ],
    "lc116_nucleo.txt": [
        {
            "label": "LC 116/2003 (Arts. 1, 3, 7, 8, 8-A, 8-B)",
            "statute": "LC116",
            "arts": ["1", "3", "7", "8", "8-A", "8-B"],
        },
    ],
    "lc160_lc24.txt": [
        {"label": "LC 160/2017 (Todos)", "statute": "LC160"},
        {"label": "LC 24/1975 (Todos)", "statute": "LC24"},
    ],
    "del406_lc192.txt": [
        {"label": "DL 406/1968 (Art. 9)", "statute": "DEL406", "arts": ["9"]},
        {"label": "LC 192/2022 (Todos)", "statute": "LC192"},
    ],
    "transicao_icms_iss_refs.txt": [
        {"label": "ADCT CF/88 (Arts. 124 a 135)", "statute": "ADCT", "ranges": [(124, 135)]},
        {"label": "EC 132/2023 (Todos)", "statute": "EC132"},
        {
            "label": "LC 214/2025 (Arts. 342 a 370, 378 a 389, 499 a 544)",
            "statute": "LCP214",
            "ranges": [(342, 370), (378, 389), (499, 544)],
        },
        {
            "label": "DECRETO 12.955/2026 (Correlatos ICMS/ISS)",
            "statute": "DEC12955",
            "regex": TRANSICAO_REGEX,
        },
    ],
}


def base_match(node_id, statute, art):
    return node_id == f"{statute}:art.{art}" or node_id.startswith(f"{statute}:art.{art}:")


def in_ranges(node_id, statute, ranges):
    m = re.match(rf"^{statute}:art\.(\d+)", node_id)
    return bool(m) and any(lo <= int(m.group(1)) <= hi for lo, hi in ranges)


def select(sec):
    statute = sec["statute"]
    pattern = re.compile(sec["regex"], re.IGNORECASE) if "regex" in sec else None
    lines = []

    for n in nodes:
        if n["status"] != "active" or n["statute"] != statute:
            continue
        if "arts" in sec and not any(base_match(n["id"], statute, a) for a in sec["arts"]):
            continue
        if "ranges" in sec and not in_ranges(n["id"], statute, sec["ranges"]):
            continue
        if pattern and not pattern.search(n["text"]):
            continue
        lines.append(f"[{n['id']}] {n['text']}")

    return lines


def extract_all():
    for name, sections in OUTPUTS.items():
        blocks = []
        counts = []

        for sec in sections:
            lines = select(sec)
            blocks.append(f"=== {sec['label']} [{len(lines)} nós] ===\n" + "\n".join(lines))
            counts.append(f"{sec['statute']}: {len(lines):4d} nós")

        out_file = OUT_DIR / name
        out_file.write_text("\n\n".join(blocks), encoding="utf-8")
        print(f"[{name}] " + " | ".join(counts) + f" -> {out_file}")


if __name__ == "__main__":
    extract_all()
