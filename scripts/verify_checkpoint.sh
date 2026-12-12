#!/usr/bin/env bash
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

CKPT="${1:-$REPO_ROOT/checkpoint/blocks.tsv}"
if [ ! -f "$CKPT" ]; then
  echo "Error: checkpoint file not found at $CKPT" >&2
  echo "Download blocks.tsv first (see README.md) or pass its path as an argument." >&2
  exit 1
fi

echo "=== [1/3] SHA-256 integrity check ==="
EXPECTED_SHA="$(awk '$2 == "blocks.tsv" {print $1}' "$REPO_ROOT/data/blocks.tsv.sha256")"
if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_SHA="$(sha256sum "$CKPT" | awk '{print $1}')"
elif command -v shasum >/dev/null 2>&1; then
  ACTUAL_SHA="$(shasum -a 256 "$CKPT" | awk '{print $1}')"
else
  ACTUAL_SHA="$(python3 -c 'import hashlib,sys; h=hashlib.sha256(); f=open(sys.argv[1],"rb"); [h.update(c) for c in iter(lambda: f.read(1<<22), b"")]; print(h.hexdigest())' "$CKPT")"
fi
if [ "$ACTUAL_SHA" != "$EXPECTED_SHA" ]; then
  echo "SHA-256 mismatch! expected=$EXPECTED_SHA actual=$ACTUAL_SHA" >&2
  exit 1
fi
echo "[PASS] SHA-256 matches $EXPECTED_SHA"

echo "=== [2/3] Full structural & seam audit (all 6,209,576 super-segments) ==="
PYTHONDONTWRITEBYTECODE=1 python3 "$REPO_ROOT/lean_proof/check_trace.py" \
  --checkpoint "$CKPT" --limit 100000000000000000 --nseg 8192

echo "=== [3/3] Independent CPU bit-exact spot-check (first & last blocks) ==="
if [ ! -x "$REPO_ROOT/spot_check" ]; then
  make -C "$REPO_ROOT" spot_check
fi
"$REPO_ROOT/spot_check" --checkpoint "$CKPT" --ids 0,6209575
