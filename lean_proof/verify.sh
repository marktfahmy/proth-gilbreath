#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

LAKE="$(command -v lake 2>/dev/null || true)"
if [ -z "$LAKE" ]; then
  LAKE="${ELAN_HOME:-$HOME/.elan}/bin/lake"
fi
if [ ! -x "$LAKE" ]; then
  echo "Error: Lean 'lake' binary not found in PATH or \${ELAN_HOME:-\$HOME/.elan}/bin/lake" >&2
  exit 1
fi

RUN_PREFIX=()
if command -v taskset >/dev/null 2>&1; then
  proof_cpus="$(python3 -c 'import os; cpus=sorted(os.sched_getaffinity(0)); print(",".join(map(str, cpus[-min(4, len(cpus)):])))')"
  RUN_PREFIX=(taskset -c "$proof_cpus")
fi

python3 refresh_audit.py
"${RUN_PREFIX[@]}" "$LAKE" clean
"${RUN_PREFIX[@]}" "$LAKE" --no-cache build 2>&1 | tee build.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Gilbreath/AxiomsAudit.lean 2>&1 | tee kernel_audit.log
python3 check_dependencies.py
python3 verify_artifacts.py
