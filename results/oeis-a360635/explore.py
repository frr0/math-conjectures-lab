#!/usr/bin/env python3
"""Computational exploration for OEIS A360635 (Stefano Spezia, Feb 2023).

a(n) is the smallest nonnegative integer k such that p(k+1) - p(k) >= n,
where p(k) = A000041(k) is the partition function.
Conjecture: except for 2, 4, and 6, the sequence includes all nonnegative integers.
"""

from __future__ import annotations

import argparse


def partition_numbers(limit: int) -> list[int]:
    """Compute p(0), p(1), ..., p(limit) via Euler's pentagonal recurrence."""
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
    parser = argparse.ArgumentParser(description="Explore OEIS A360635")
    parser.add_argument("--limit", type=int, default=200, help="Max k to inspect")
    args = parser.parse_args()

    p = partition_numbers(args.limit + 1)
    delta = [p[k + 1] - p[k] for k in range(args.limit + 1)]

    missing = [k for k in range(1, args.limit + 1) if delta[k] <= max(delta[:k])]
    non_strict = [k for k in range(7, args.limit + 1) if delta[k] <= delta[k - 1]]

    # Compute initial terms a(0)..a(68)
    terms = []
    for n in range(69):
        k = 0
        while delta[k] < n:
            k += 1
        terms.append(k)

    print(f"Checked 0 <= k <= {args.limit}:")
    print(f"  Missing values of a(n): {missing}")
    print(f"  Violations of strict increase for k >= 7: {non_strict}")
    print(f"  First 25 terms of A360635: {terms[:25]}")
    return 0 if missing == [2, 4, 6] and not non_strict else 1


if __name__ == "__main__":
    raise SystemExit(main())
