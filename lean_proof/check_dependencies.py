#!/usr/bin/env python3
"""Check logical dependency output against Lean's standard dependency whitelist."""
from pathlib import Path
import json
import re

source = Path("Gilbreath/AxiomsAudit.lean").read_text()
log = Path("kernel_audit.log").read_text()
expected = re.findall(r"^#print axioms (\S+)$", source, re.M)
entries = {}
for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", log):
    entries[match[1]] = [x.strip() for x in (match[2] or "").split(",") if x.strip()]
allowed = {"propext", "Classical.choice", "Quot.sound"}
missing = [name for name in expected if name not in entries]
unexpected = {name: deps for name, deps in entries.items() if not set(deps) <= allowed}
result = {"declarations_requested": len(expected), "declarations_checked": len(entries),
          "missing_declarations": missing, "unexpected_dependencies": unexpected,
          "allowed_dependencies": sorted(allowed),
          "all_dependencies_standard": not missing and not unexpected,
          "end_to_end_algorithm_theorem_kernel_checked": "Gilbreath.gilbreath_algorithm_sound" in entries and not unexpected}
Path("dependency_audit.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
raise SystemExit(0 if result["all_dependencies_standard"] else 1)
