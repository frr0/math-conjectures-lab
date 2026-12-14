"""Computational exploration of OEIS A382814 (Fibonachos game).

Tests Peter Kagey's two conjectures from OEIS A382814:
1. a(n) = n/2 iff n in {2, 8, 10, 32}.
2. For n > 32, a(n) > n/2 iff F(m) - 1 <= n <= F(m+1) - 2 for some odd m.

Also verifies the exact recurrence for D(n) = 2*a(n) - n and checks tight
inductive bounds on |D(n)| for n < F(k+1).
"""

from __future__ import annotations

import argparse


def fib_upto(limit: int) -> list[int]:
    """Return [F(0), F(1), ..., F(M)] where F(M) > limit."""
    fibs = [0, 1]
    while fibs[-1] <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    return fibs


def a382814(n: int, fibs: list[int]) -> int:
    """Direct simulation matching the Mathematica definition on OEIS A382814."""
    m = n
    i = 1
    p = True
    c = 0
    while m > 0:
        if fibs[i] > m:
            i = 1
        if p:
            c += fibs[i]
        m -= fibs[i]
        i += 1
        p = not p
    return c


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=20000)
    args = parser.parse_args()

    N = args.limit
    fibs = fib_upto(N + 10)

    # 1. Check first 30 terms against OEIS A382814
    oeis_prefix = [
        1, 1, 2, 3, 3, 4, 3, 4, 4, 5, 6, 8, 8, 9, 9, 9, 10, 10, 12, 8,
        9, 9, 10, 11, 11, 12, 11, 12, 12, 13, 14, 16, 21, 21, 22, 22,
    ]
    vals = [0] + [a382814(n, fibs) for n in range(1, N + 1)]
    assert vals[1 : 1 + len(oeis_prefix)] == oeis_prefix, "Prefix mismatch!"
    print(f"Prefix check passed ({len(oeis_prefix)} terms match OEIS A382814).")

    # 2. Check both conjectures up to N
    D = [2 * vals[n] - n for n in range(N + 1)]
    zeros = [n for n in range(1, N + 1) if D[n] == 0]
    print(f"n in [1..{N}] with 2*a(n) == n: {zeros}")

    # Check interval sign conjecture for n > 32
    m = 3
    mismatches = 0
    for n in range(1, N + 1):
        while n > fibs[m + 1] - 2:
            m += 1
        assert fibs[m] - 1 <= n <= fibs[m + 1] - 2
        k = m - 2
        r = n - (fibs[m] - 1)
        # Check recurrence: D(n) = ((-1)^(k-1) * F(k-1) + 1) + (-1)^k * D(r)
        expected = ((-1) ** (k - 1) * fibs[k - 1] + 1) + ((-1) ** k) * D[r]
        assert D[n] == expected, f"Recurrence failed at n={n}"
        if n > 32:
            if (m % 2 == 1 and not (D[n] > 0)) or (m % 2 == 0 and not (D[n] < 0)):
                mismatches += 1
    print(f"Recurrence verified for all 1 <= n <= {N}.")
    print(f"Conjecture 2 mismatches for 32 < n <= {N}: {mismatches}")

    # 3. Inspect min/max of D(r) for 0 <= r < F(m) and compare with F(m-2)
    print("\nBounds for r < F(m) (i.e. k = m - 2):")
    print(f"{'m':>3} {'F(m)':>7} {'F(m-2)':>7} {'min D':>7} {'max D':>7} {'F(m-2)-1':>9} {'max<=F(m-2)-2?':>15}")
    for idx in range(3, len(fibs)):
        fm = fibs[idx]
        if fm - 1 > N:
            break
        sub = D[:fm]
        lo, hi = min(sub), max(sub)
        fm2 = fibs[idx - 2]
        ok = max(abs(lo), abs(hi)) <= fm2 - 2
        print(f"{idx:>3} {fm:>7} {fm2:>7} {lo:>7} {hi:>7} {fm2-1:>9} {str(ok):>15}")


if __name__ == "__main__":
    main()
