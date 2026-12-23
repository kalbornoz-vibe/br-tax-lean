import json
import shutil
import subprocess
from pathlib import Path

AST_DIR = Path("data/ast_json")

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
    prompt = f"""Read `{registry_file}` (format: NODE_ID | STATUS; STATUS is active, superseded, revoked or vetoed).
The registry was produced by an automatic HTML parser of planalto.gov.br and may itself be wrong.
Audit these {len(batch)} Brazilian tax law candidates for genuine drafting faults in the LAW
(dead/revoked references, wrong hierarchy wording, duplicate numbering, or unclosed parentheses).
Ignore valid transitional phase-in rules (2026–2033) and valid references to external laws not in the registry (e.g. Código Civil, Lei das S.A., Lei 9.430).

Before calling something a fault of the law, ask whether it is better explained by the extraction:
a node attached to the wrong article because a heading was missed, a lost "-A" suffix, an old version
not marked as superseded, a note split from its paragraph, or a target article absent from the registry.
Those are "extraction_artifact" (is_real_fault = false). Use a law-fault category only when the text
itself, as quoted, shows the defect.

Return ONLY a valid JSON array of objects with keys:
- "source_id": string
- "is_real_fault": boolean
- "fault_category": "valid_no_fault" | "extraction_artifact" | "dead_or_revoked_reference" | "wrong_hierarchy_word" | "duplicate_numbering" | "unclosed_parenthesis"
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
        else {"done_ids": [], "faults": [], "artifacts": []}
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
            elif v.get("fault_category") == "extraction_artifact":
                progress.setdefault("artifacts", []).append(v)

        progress["done_ids"].extend(c["source_id"] for c in batch)
        PROGRESS_FILE.write_text(
            json.dumps(progress, ensure_ascii=False, indent=2), encoding="utf-8"
        )

    print(
        f"Run stopped/finished. Total confirmed faults so far: {len(progress['faults'])}"
    )


if __name__ == "__main__":
    main()
