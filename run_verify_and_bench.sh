#!/usr/bin/env bash
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$REPO_ROOT"

TEST_GPU="${TEST_GPU:-0}"
BENCH_GPUS="${BENCH_GPUS:-0,1}"

if [ ! -x "$REPO_ROOT/gilbreath_gpu" ]; then
  make -C "$REPO_ROOT" gilbreath_gpu
fi

rm -f "$REPO_ROOT/verify_and_bench.DONE"
{
  echo "=== [1/2] Full 10^13 Odlyzko Verification (GPU $TEST_GPU) ==="
  date
  "$REPO_ROOT/gilbreath_gpu" --test --gpus "$TEST_GPU" --test-limit 10000000000000
  echo ""
  echo "=== [2/2] Multi-Height Certified Throughput Benchmark (GPUs $BENCH_GPUS) ==="
  date
  "$REPO_ROOT/gilbreath_gpu" --bench --gpus "$BENCH_GPUS"
  echo ""
  echo "=== ALL DONE ==="
  date
} 2>&1 | tee "$REPO_ROOT/verify_and_bench.log"
echo "EXIT_CODE=${PIPESTATUS[0]}" > "$REPO_ROOT/verify_and_bench.DONE"
