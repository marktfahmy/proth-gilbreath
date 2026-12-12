#!/usr/bin/env python3
"""Read-only, single-process diagnostic checker; this is not a Lean proof.

Inspect a fixed byte-length prefix of the growing checkpoint. An unfinished
last line is excluded. Reject duplicate matching records, unlike the production
last-record-wins loader. No GPU or production writes are performed.
"""
import argparse
import hashlib
import json
import math
import os
from datetime import datetime, timezone
from pathlib import Path

SEG = 1966080
FIELDS = ("super_id core_L core_H halo_H core_primes halo_primes first_p "
          "first_seg_last_p first_seg_cnt core_last_p halo_first_p halo_last_p "
          "max_gap k_window core_max_k gap_digest unresolved overflow gpu_id wall_ms").split()


def initial_prefix():
    end = 2 * SEG
    composite = bytearray(end)
    composite[0:2] = b"\1\1"
    for p in range(2, math.isqrt(end - 1) + 1):
        if not composite[p]:
            start = p * p
            composite[start:end:p] = b"\1" * (((end - 1 - start) // p) + 1)
    primes = [i for i in range(2, end) if not composite[i]]
    core = sum(p < SEG for p in primes)
    first = primes[:4097]
    for k in range(1, 4097):
        first = [abs(a - b) for a, b in zip(first, first[1:])]
        if first[0] != 1:
            raise ValueError(f"Independent CPU first-column failure at {k}")
    gaps = [(b - a) // 2 for a, b in zip(primes[1:], primes[2:])]
    max_gap = 2 * max(gaps)
    g = 1
    for k in range(1, 4098):
        if any(x > 1 for x in gaps[:core - 1]):
            g = k + 1
        if all(x <= 1 for x in gaps):
            return {"core_primes": core, "halo_primes": len(primes) - core,
                    "halo_first_p": primes[core], "halo_last_p": primes[-1],
                    "k_window": k, "core_max_k": g, "max_gap": max_gap,
                    "first_column_through": 4096}
        gaps = [abs(a - b) for a, b in zip(gaps, gaps[1:])]
    raise ValueError("Independent CPU prefix did not settle")


def inspect(path, limit, nseg):
    if not (2 * SEG < limit <= 10**18 and limit % 2 == 0 and 2 <= nseg <= 8192):
        raise ValueError("Invalid requested limit or segment count")
    initial = initial_prefix()
    span = (nseg - 1) * SEG
    tasks = (limit - SEG + span - 1) // span
    seen = bytearray(tasks)
    pending = {}
    frontier = 0
    frontier_H = SEG
    total_primes = initial["core_primes"]
    previous = (initial["halo_first_p"], initial["halo_last_p"], initial["halo_primes"])
    max_k = initial["k_window"]
    max_g = initial["core_max_k"]
    max_gap = initial["max_gap"]
    min_halo = initial["halo_primes"]
    min_halo_sid = "CPU initialization"
    errors = []
    error_count = 0
    records = 0
    ignored_geometry = 0
    partial_tail_bytes = 0
    digest = hashlib.sha256()

    def reject(message):
        nonlocal error_count
        error_count += 1
        if len(errors) < 30:
            errors.append(message)

    with path.open("rb") as f:
        stat = os.fstat(f.fileno())
        remaining = stat.st_size
        while remaining:
            line = f.readline(remaining)
            remaining -= len(line)
            digest.update(line)
            if not line.endswith(b"\n"):
                partial_tail_bytes = len(line)
                break
            if not line.strip() or line.startswith(b"#"):
                continue
            parts = line.split()
            if len(parts) != 20:
                reject("Malformed complete record")
                continue
            try:
                vals = [int(v, 16 if i == 15 else 10) for i, v in enumerate(parts[:19])]
                float(parts[19])
            except ValueError:
                reject("Unparseable complete record")
                continue
            r = dict(zip(FIELDS[:19], vals))
            sid = r["super_id"]
            if not (0 <= sid < tasks):
                ignored_geometry += 1
                continue
            L = SEG + sid * span
            H = min(limit, L + span)
            HH = min(limit, H + SEG)
            if (r["core_L"], r["core_H"], r["halo_H"]) != (L, H, HH):
                ignored_geometry += 1
                continue
            if seen[sid]:
                reject(f"Duplicate matching super_id {sid}; strict checker requires reconciliation")
                continue
            seen[sid] = 1
            records += 1
            if any(v < 0 for v in vals) or any(v >= 2**64 for v in vals[:12]):
                reject(f"Invalid unsigned field at {sid}")
            if r["unresolved"] or r["overflow"]:
                reject(f"Error flags set at {sid}")
            if not (1 <= r["k_window"] <= 4096):
                reject(f"Settlement row outside first-column bound at {sid}")
            if not (1 <= r["core_max_k"] <= r["k_window"]):
                reject(f"Inconsistent core row bound at {sid}")
            if r["max_gap"] > 4096 or r["max_gap"] % 2:
                reject(f"Invalid full-gap bound at {sid}")
            if HH == H and r["halo_primes"] != 0:
                reject(f"Unexpected final halo count at {sid}")
            max_k = max(max_k, r["k_window"])
            max_g = max(max_g, r["core_max_k"])
            max_gap = max(max_gap, r["max_gap"])
            if HH > H and r["halo_primes"] < min_halo:
                min_halo, min_halo_sid = r["halo_primes"], sid
            pending[sid] = r
            while frontier in pending:
                q = pending.pop(frontier)
                triple = (q["first_p"], q["first_seg_last_p"], q["first_seg_cnt"])
                if q["core_L"] != frontier_H or triple != previous:
                    reject(f"Seam mismatch at {frontier}")
                total_primes += q["core_primes"]
                frontier_H = q["core_H"]
                if q["halo_H"] > q["core_H"]:
                    previous = (q["halo_first_p"], q["halo_last_p"], q["halo_primes"])
                frontier += 1
    if min_halo < max_k:
        reject("An earlier halo is shorter than the observed maximum settlement row")
    complete = frontier == tasks and frontier_H == limit
    expected = {10**17: 2623557157654233, 10**18: 24739954287740860}.get(limit)
    endpoint_matches = None
    if complete and expected is not None:
        endpoint_matches = total_primes == expected
        if not endpoint_matches:
            reject("Endpoint count disagrees with source's milestone table")
    return {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "checkpoint": str(path), "snapshot_bytes": stat.st_size,
        "snapshot_sha256": digest.hexdigest(), "excluded_partial_tail_bytes": partial_tail_bytes,
        "limit": limit, "nseg": nseg, "expected_tasks": tasks, "matching_records": records,
        "ignored_geometry_records": ignored_geometry, "contiguous_records": frontier,
        "pending_out_of_order_records": len(pending), "frontier_H": frontier_H,
        "cumulative_reported_primes": total_primes, "observed_max_K": max_k,
        "observed_reported_max_G": max_g, "observed_max_gap": max_gap,
        "minimum_halo_primes_including_CPU": min_halo, "minimum_halo_location": min_halo_sid,
        "independent_CPU_prefix": initial, "structural_error_count": error_count, "errors": errors,
        "complete_to_target": complete, "source_endpoint_count_matches": endpoint_matches,
        "structural_checks_pass": error_count == 0,
        "formal_certification": False,
        "scope": "Structural checks of an observed trace prefix plus independent CPU initialization. Does not prove GPU execution refinement or certify the unfinished target."
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    default_ckpt = Path(__file__).resolve().parent.parent / "checkpoint" / "blocks.tsv"
    ap.add_argument("--checkpoint", type=Path, default=default_ckpt)
    ap.add_argument("--limit", type=int, default=10**17)
    ap.add_argument("--nseg", type=int, default=8192)
    args = ap.parse_args()
    result = inspect(args.checkpoint.expanduser(), args.limit, args.nseg)
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result["structural_checks_pass"] else 1)
