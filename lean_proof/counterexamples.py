#!/usr/bin/env python3
"""CPU-only, exact-integer audit examples, not a prime-array counterexample.

No executable under the production directory is invoked. The final G example
uses permitted half-gap inputs, but does not claim they arise from actual primes.
"""
import json


def final_g_example():
    row = [1] * 4353
    row[4052] = 2
    row[4352] = 3
    exact_g = tracked_core_g = 1
    fast_g = 257
    for k in range(1, 4098):
        if any(x > 1 for x in row):
            exact_g = k + 1
        if any(x > 1 for x in row[:1024]):
            tracked_core_g = k + 1
            if k >= 257:
                fast_g = k + 1
        if all(x <= 1 for x in row):
            return {"total_gaps": 4353, "num_core_blocks": 1,
                    "tile_in_len": 4353, "tracked_core_len": 1024,
                    "K_window": k, "full_domain_G": exact_g,
                    "true_tracked_core_G": tracked_core_g,
                    "fast_reported_G": fast_g,
                    "all_inputs_positive_and_at_most_2048": True,
                    "comes_from_actual_primes": "not established"}
        row = [abs(a-b) for a, b in zip(row, row[1:])]
    raise RuntimeError("Example did not settle")


if __name__ == "__main__":
    result = final_g_example()
    assert result["K_window"] == 301
    assert result["full_domain_G"] == 301
    assert result["true_tracked_core_G"] == 1
    assert result["fast_reported_G"] == 257
    print(json.dumps(result, indent=2))
