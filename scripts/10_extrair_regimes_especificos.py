import json
import re
from pathlib import Path

nodes = json.loads(Path("data/ast_json/all_nodes.json").read_text(encoding="utf-8"))
OUT_DIR = Path("data/ast_json/regimes")
OUT_DIR.mkdir(parents=True, exist_ok=True)

REGIMES = {
    "combustiveis": {
        "lcp_range": (172, 180),
        "dec_regex": r"\b(?:combustíve(?:l|is)|monofásic[oa]|biocombustíve(?:l|is)|etanol|gasolina|óleo\s+diesel)\b",
    },
    "servicos_financeiros": {
        "lcp_range": (181, 233),
        "dec_regex": r"\b(?:serviços\s+financeiros|instituições\s+financeiras|spread|seguros|previdência\s+complementar|capitalização)\b",
    },
    "planos_saude": {
        "lcp_range": (234, 243),
        "dec_regex": r"\b(?:planos\s+de\s+assistência\s+à\s+saúde|operadoras\s+de\s+planos|co-participação|coparticipação)\b",
    },
    "bens_imoveis": {
        "lcp_range": (251, 270),
        "dec_regex": r"\b(?:bens\s+imóveis|redutor\s+de\s+ajuste|redutor\s+social|incorporação\s+imobiliária|locação\s+de\s+imóvel)\b",
    },
    "zfm_alc": {
        "lcp_range": (438, 471),
        "dec_regex": r"\b(?:Zona\s+Franca\s+de\s+Manaus|Áreas\s+de\s+Livre\s+Comércio|SUFRAMA|indústria\s+incentivada)\b",
    },
}

def extract_all():
    for name, cfg in REGIMES.items():
        start_art, end_art = cfg["lcp_range"]
        dec_pattern = re.compile(cfg["dec_regex"], re.IGNORECASE)

        lcp_lines = []
        dec_lines = []

        for n in nodes:
            if n["status"] != "active":
                continue

            if n["statute"] == "LCP214":
                m = re.match(r"^LCP214:art\.(\d+)", n["id"])
                if m and start_art <= int(m.group(1)) <= end_art:
                    lcp_lines.append(f"[{n['id']}] {n['text']}")

            elif n["statute"] == "DEC12955":
                if dec_pattern.search(n["text"]):
                    dec_lines.append(f"[{n['id']}] {n['text']}")

        out_file = OUT_DIR / f"{name}.txt"
        content = (
            f"=== LC 214/2025 (Arts. {start_art} a {end_art}) [{len(lcp_lines)} nós] ===\n"
            + "\n".join(lcp_lines)
            + f"\n\n=== DECRETO 12.955/2026 (Correlatos) [{len(dec_lines)} nós] ===\n"
            + "\n".join(dec_lines)
        )
        out_file.write_text(content, encoding="utf-8")
        print(f"[{name}] LC 214: {len(lcp_lines):3d} nós | Decreto 12.955: {len(dec_lines):3d} nós -> {out_file}")

if __name__ == "__main__":
    extract_all()
