#!/usr/bin/env bash
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$REPO_ROOT"

GPUS="${GPUS:-0,1}"
LIMIT="${LIMIT:-100000000000000000}"
CHECKPOINT_DIR="${CHECKPOINT_DIR:-$REPO_ROOT/checkpoint}"

if [ ! -x "$REPO_ROOT/gilbreath_gpu" ]; then
  make -C "$REPO_ROOT" gilbreath_gpu
fi

rm -f "$REPO_ROOT/sweep_1e17.DONE"
{
  echo "=== Gilbreath Conjecture Verified GPU Sweep to $LIMIT (GPUs $GPUS) ==="
  date
  "$REPO_ROOT/gilbreath_gpu" --sweep --gpus "$GPUS" \
    --limit "$LIMIT" \
    --nseg 8192 \
    --pcut 98304 \
    --ppriv 256 \
    --pmed 500000 \
    --spot-every 100 \
    --checkpoint "$CHECKPOINT_DIR"
  echo ""
  echo "=== SWEEP FINISHED ==="
  date
} 2>&1 | tee -a "$REPO_ROOT/sweep_1e17.log"
echo "EXIT_CODE=${PIPESTATUS[0]}" > "$REPO_ROOT/sweep_1e17.DONE"
