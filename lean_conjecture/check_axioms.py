#!/usr/bin/env python3
"""Verify source cleanliness and trust-level-0 axiom logs for lean_conjecture."""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROHIBITED_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"(?m)^\s*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("ofReduceBool", re.compile(r"ofReduceBool")),
    ("trustCompiler", re.compile(r"trustCompiler")),
]


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_sources() -> int:
    lean_files = sorted(
        list(ROOT.glob("*.lean"))
        + list((ROOT / "Conjecture").glob("*.lean"))
        + list((ROOT / "integration").glob("*.lean"))
    )
    hits = []
    for path in lean_files:
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for label, pat in PROHIBITED_PATTERNS:
            if pat.search(cleaned):
                hits.append({"file": str(path.relative_to(ROOT)), "keyword": label})
    if hits:
        print(json.dumps({"error": "prohibited_keywords", "hits": hits}, indent=2))
        sys.exit(1)
    return len(lean_files)


def parse_axiom_log(path: Path) -> tuple[dict[str, list[str]], list[str]]:
    deps: dict[str, list[str]] = {}
    bad: list[str] = []
    text = path.read_text(encoding="utf-8")
    for line in text.splitlines():
        if "error:" in line.lower():
            bad.append(f"{path.name}: {line.strip()}")
    dep_re = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
    no_dep_re = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    for m in dep_re.finditer(text):
        name = m.group(1)
        axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
        deps[name] = axioms
        for ax in axioms:
            if ax not in ALLOWED_AXIOMS:
                bad.append(f"{name}: disallowed axiom {ax}")
    for m in no_dep_re.finditer(text):
        deps[m.group(1)] = []
    return deps, bad


def main() -> None:
    lean_count = check_sources()
    log_dir = ROOT / ".lake" / "verification"
    expected_logs = [
        "axioms_audit.log",
        "neon_audit.log",
        "astra63_audit.log",
        "astra63_explore_audit.log",
        "astra63_cht_audit.log",
        "erh_persistence_audit.log",
        "grh_branch_audit.log",
        "post_grh_audit.log",
        "turn_round_audit.log",
        "refined_turns_audit.log",
        "extensions_audit.log",
        "density_one_audit.log",
        "sweep_adapter.log",
        "neon_sweep_adapter.log",
    ]

    all_deps: dict[str, list[str]] = {}
    per_log_counts: dict[str, int] = {}
    errors: list[str] = []
    for log_name in expected_logs:
        p = log_dir / log_name
        if not p.is_file():
            errors.append(f"missing audit log: {log_name}")
            continue
        deps, bad = parse_axiom_log(p)
        per_log_counts[log_name] = len(deps)
        if not deps:
            errors.append(f"empty audit log: {log_name}")
        errors.extend(bad)
        all_deps.update(deps)

    axioms_used = sorted({ax for axs in all_deps.values() for ax in axs})
    summary = {
        "lean_files_scanned": lean_count,
        "prohibited_keyword_hits": 0,
        "kernel_trust_level": 0,
        "audited_declarations": len(all_deps),
        "per_log_counts": per_log_counts,
        "axioms_used": axioms_used,
        "all_dependencies_standard": (len(errors) == 0 and set(axioms_used).issubset(ALLOWED_AXIOMS)),
    }
    print(json.dumps(summary, indent=2))
    if errors:
        print("ERRORS:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
