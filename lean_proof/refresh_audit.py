#!/usr/bin/env python3
"""Regenerate the complete theorem dependency audit from local Lean modules."""
from pathlib import Path
import json
import re

modules = sorted(p for p in Path('Gilbreath').glob('*.lean') if p.name != 'AxiomsAudit.lean')
entries = []
for path in modules:
    text = path.read_text()
    namespaces = re.findall(r'^namespace\s+(\S+)\s*$', text, re.M)
    if len(namespaces) != 1:
        raise SystemExit(f'Expected one explicit namespace in {path}, found {namespaces}')
    namespace = namespaces[0]
    for match in re.finditer(r'^(?:@\[[^\n]*\]\s*)?theorem\s+(\S+)', text, re.M):
        name = match[1]
        entries.append({'module': str(path), 'line': text[:match.start()].count('\n')+1,
                        'name': f'{namespace}.{name}'})
if len({entry['name'] for entry in entries}) != len(entries):
    raise SystemExit('Duplicate declaration names in theorem inventory')
imports = '\n'.join(f'import Gilbreath.{path.stem}' for path in modules)
prints = '\n'.join(f"#print axioms {entry['name']}" for entry in entries)
Path('Gilbreath/AxiomsAudit.lean').write_text(imports+'\n\n'+prints+'\n')
Path('Gilbreath.lean').write_text(imports+'\nimport Gilbreath.AxiomsAudit\n')
Path('theorem_inventory.json').write_text(json.dumps(entries, indent=2)+'\n')
print(json.dumps({'modules': len(modules), 'theorems': len(entries)}))
