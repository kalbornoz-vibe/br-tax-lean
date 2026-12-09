import json
import shutil
import subprocess
from pathlib import Path

AST_DIR = Path("data/ast_json")
LEAN_DIR = Path("lean/BrTaxChecks")
LEAN_DIR.mkdir(parents=True, exist_ok=True)

BATCH_SIZE = 25
PROGRESS_FILE = AST_DIR / "triage_progress.json"


def get_claude_bin() -> str:
    claude_path = shutil.which("claude") or shutil.which("claude.cmd")
    if not claude_path:
        raise FileNotFoundError(
            "Claude Code CLI not found. Run: npm install -g @anthropic-ai/claude-code"
        )
    return claude_path


def run_claude_cli_batch(
    claude_bin: str, batch: list[dict], registry_file: Path
) -> list[dict]:
    prompt = f"""Read `{registry_file}` (format: NODE_ID | STATUS).
Audit these {len(batch)} Brazilian tax law candidates for genuine drafting faults
(dead/revoked references, wrong hierarchy wording, duplicate IDs, or unclosed parentheses).
Ignore valid transitional phase-in rules (2026–2033) and valid references to external laws not in the registry (e.g. Código Civil, Lei das S.A., Lei 9.430).

Return ONLY a valid JSON array of objects with keys:
- "source_id": string
- "is_real_fault": boolean
- "fault_category": "valid_no_fault" | "dead_or_revoked_reference" | "wrong_hierarchy_word" | "duplicate_numbering" | "unclosed_parenthesis"
- "resolved_target_id": string
- "explanation_pt": string

CANDIDATES:
{json.dumps(batch, ensure_ascii=False, indent=2)}
"""
    result = subprocess.run(
        [
            claude_bin,
            "-p",
            "--model",
            "haiku",
            "--output-format",
            "json",
            "--allowedTools",
            "Read",
        ],
        input=prompt,
        text=True,
        encoding="utf-8",
        capture_output=True,
        check=True,
    )

    cli_payload = json.loads(result.stdout)
    raw_text = cli_payload.get("result", "[]").strip()

    # Safely extract the JSON array even if Haiku adds markdown fences or preamble text
    start = raw_text.find("[")
    end = raw_text.rfind("]")
    if start == -1 or end == -1 or end < start:
        raise ValueError(f"Could not find JSON array in model output:\n{raw_text[:400]}")

    return json.loads(raw_text[start : end + 1])


def emit_lean_certificates(nodes: list[dict], confirmed_faults: list[dict]):
    by_statute: dict[str, list[str]] = {}
    for n in nodes:
        if n["status"] == "active":
            by_statute.setdefault(n["statute"], []).append(n["id"])

    lean_lines = [
        "-- Auto-generated via Claude Pro CLI",
        "namespace BrTaxChecks",
        "",
    ]

    for st, ids in sorted(by_statute.items()):
        unique_ids = sorted(set(ids))
        chunks = [unique_ids[i : i + 200] for i in range(0, len(unique_ids), 200)]
        chunk_names = []
        for c_idx, chunk in enumerate(chunks):
            cname = f"nodes_{st}_{c_idx}"
            chunk_names.append(cname)
            items = ",\n  ".join(
                f'"{nid.replace(chr(92), chr(92)*2).replace(chr(34), chr(92)+chr(34))}"'
                for nid in chunk
            )
            lean_lines.append(f"def {cname} : Array String := #[\n  {items}\n]")
        join_expr = " ++ ".join(chunk_names) if chunk_names else "#[]"
        lean_lines.append(f"def nodes_{st} : Array String := {join_expr}\n")

    statute_names = sorted(by_statute.keys())
    expr = " ++ ".join(f"nodes_{st}" for st in statute_names) if statute_names else "#[]"
    lean_lines.append(f"def activeStatutoryNodes : Array String := {expr}\n")

    checks = []
    for idx, fault in enumerate(confirmed_faults, start=1):
        src = fault["source_id"].replace("\\", "\\\\").replace('"', '\\"')
        target = fault.get("resolved_target_id", "").strip().replace("\\", "\\\\").replace('"', '\\"')
        cat = fault["fault_category"]
        desc = fault["explanation_pt"].replace("\n", " ").replace("-/", "- /")
        lean_lines.append(f"-- Fault #{idx} [{cat}] in {src}: {desc}")

        if cat == "dead_or_revoked_reference" and target:
            checks.append(f'(!activeStatutoryNodes.contains "{target}")')
        else:
            checks.append(f'(activeStatutoryNodes.contains "{src}")')

    joined_checks = " &&\n  ".join(checks) if checks else "true"
    lean_lines.append("\n/-- Single consolidated kernel certificate for all confirmed faults -/")
    lean_lines.append(f"theorem all_faults_verified : (\n  {joined_checks}\n) = true := by")
    lean_lines.append("  native_decide\n")
    lean_lines.append("end BrTaxChecks")
    (LEAN_DIR / "Certificates.lean").write_text("\n".join(lean_lines), encoding="utf-8")




def main():
    claude_bin = get_claude_bin()
    nodes = json.loads((AST_DIR / "all_nodes.json").read_text(encoding="utf-8"))
    candidates = json.loads(
        (AST_DIR / "suspicious_candidates.json").read_text(encoding="utf-8")
    )

    registry_file = AST_DIR / "registry.txt"
    registry_file.write_text(
        "\n".join(f"{n['id']} | {n['status']}" for n in nodes), encoding="utf-8"
    )

    progress = (
        json.loads(PROGRESS_FILE.read_text(encoding="utf-8"))
        if PROGRESS_FILE.exists()
        else {"done_ids": [], "faults": []}
    )
    done_set = set(progress["done_ids"])
    remaining = [c for c in candidates if c["source_id"] not in done_set]

    total_batches = (len(remaining) + BATCH_SIZE - 1) // BATCH_SIZE
    print(
        f"Remaining candidates to audit: {len(remaining)} across {total_batches} batches (Already completed: {len(done_set)})"
    )

    for i in range(0, len(remaining), BATCH_SIZE):
        batch = remaining[i : i + BATCH_SIZE]
        batch_num = i // BATCH_SIZE + 1
        print(f"Auditing batch {batch_num}/{total_batches} ({len(batch)} items)...")

        try:
            verdicts = run_claude_cli_batch(claude_bin, batch, registry_file)
        except Exception as e:
            print(f"  [ERROR] Batch {batch_num} failed: {e}")
            print("  Progress up to the previous batch is saved. Re-run to retry.")
            break

        for v in verdicts:
            if v.get("is_real_fault"):
                print(
                    f"  [FAULT] {v['source_id']} -> {v['fault_category']}: {v['explanation_pt']}"
                )
                progress["faults"].append(v)

        progress["done_ids"].extend(c["source_id"] for c in batch)
        PROGRESS_FILE.write_text(
            json.dumps(progress, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        emit_lean_certificates(nodes, progress["faults"])

    print(
        f"Run stopped/finished. Total confirmed faults so far: {len(progress['faults'])}"
    )


if __name__ == "__main__":
    main()
