#!/usr/bin/env python3
"""Deterministic verification script for OEIS A360635 (Stefano Spezia, Feb 2023).

Verifies:
1. Initial terms a(0)..a(25) match OEIS A360635.
2. Small values p(0)..p(8) and delta(k) = p(k+1) - p(k) for k = 0..7.
3. Strict monotonicity of delta(k) for 7 <= k <= 100 and exact missing set {2, 4, 6}.
"""

from __future__ import annotations


def partition_numbers(limit: int) -> list[int]:
    p = [0] * (limit + 1)
    p[0] = 1
    for n in range(1, limit + 1):
        total = 0
        k = 1
        while True:
            g1 = k * (3 * k - 1) // 2
            g2 = k * (3 * k + 1) // 2
            if g1 > n:
                break
            sign = 1 if (k % 2 == 1) else -1
            total += sign * p[n - g1]
            if g2 <= n:
                total += sign * p[n - g2]
            k += 1
        p[n] = total
    return p


def main() -> int:
    limit = 100
    p = partition_numbers(limit + 1)
    assert p[:9] == [1, 1, 2, 3, 5, 7, 11, 15, 22], f"Unexpected p(0..8): {p[:9]}"

    delta = [p[k + 1] - p[k] for k in range(limit + 1)]
    assert delta[:8] == [0, 1, 1, 2, 2, 4, 4, 7], f"Unexpected delta(0..7): {delta[:8]}"

    # Check A360635 initial terms (offset 0)
    expected_prefix = [
        0, 1, 3, 5, 5, 7, 7, 7, 8, 9, 9, 9, 9, 10, 10,
        11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13,
    ]
    computed = []
    for n in range(len(expected_prefix)):
        k = 0
        while delta[k] < n:
            k += 1
        computed.append(k)
    assert computed == expected_prefix, f"Prefix mismatch: {computed}"

    # Check monotonicity for all k >= 0 and strict increase for k >= 7
    for k in range(limit):
        assert delta[k] <= delta[k + 1], f"Monotonicity failed at k={k}"
    for k in range(6, limit):
        assert delta[k] < delta[k + 1], f"Strict increase failed at k={k}"

    missing = [k for k in range(1, limit + 1) if delta[k] <= delta[k - 1]]
    assert missing == [2, 4, 6], f"Unexpected missing set: {missing}"

    print("Verified OEIS A360635 prefix, delta(0..7), and strict monotonicity for 7 <= k <= 100.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
