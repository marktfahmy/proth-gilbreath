#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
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

# Ensure lean_proof's Gilbreath.Problem.olean exists for integration adapters
PROOF_LIB="$REPO_ROOT/lean_proof/.lake/build/lib/lean"
if [ ! -f "$PROOF_LIB/Gilbreath/Problem.olean" ]; then
  echo "Building lean_proof Gilbreath.Problem for integration bridge..."
  (cd "$REPO_ROOT/lean_proof" && "${RUN_PREFIX[@]}" "$LAKE" build Gilbreath.Problem)
fi

echo "Building all lean_conjecture modules..."
"${RUN_PREFIX[@]}" "$LAKE" clean
"${RUN_PREFIX[@]}" "$LAKE" --no-cache build

mkdir -p .lake/verification
echo "Running trust-level-0 (-t0) kernel axiom audits..."
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/AxiomsAudit.lean > .lake/verification/axioms_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/NeonAudit.lean > .lake/verification/neon_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/Astra63Audit.lean > .lake/verification/astra63_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/Astra63ExploreAudit.lean > .lake/verification/astra63_explore_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/Astra63CHTAudit.lean > .lake/verification/astra63_cht_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/ERHPersistenceAudit.lean > .lake/verification/erh_persistence_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/GRHBranchAudit.lean > .lake/verification/grh_branch_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/PostGRHAudit.lean > .lake/verification/post_grh_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/TurnRoundAudit.lean > .lake/verification/turn_round_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/RefinedTurnsAudit.lean > .lake/verification/refined_turns_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/ExtensionsAudit.lean > .lake/verification/extensions_audit.log
"${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 Conjecture/DensityOneAudit.lean > .lake/verification/density_one_audit.log

LEAN_PATH="$PROOF_LIB${LEAN_PATH:+:$LEAN_PATH}" \
  "${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 integration/SweepAdapter.lean > .lake/verification/sweep_adapter.log
LEAN_PATH="$PROOF_LIB${LEAN_PATH:+:$LEAN_PATH}" \
  "${RUN_PREFIX[@]}" "$LAKE" env lean -j1 -M4096 -t0 integration/NeonSweepAdapter.lean > .lake/verification/neon_sweep_adapter.log

python3 check_axioms.py
