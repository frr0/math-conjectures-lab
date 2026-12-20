#!/usr/bin/env python3
"""Computational exploration for OEIS A398180.

Triangle (Mats Granvik, Aug 2026):

    T(n, 1) = 1,
    T(n, k) = (n - 1) * Sum_{i=1..n-1} T(n - i, k - 1)   (k >= 2),

with the convention T(n, k) = 0 for k > n.

The OEIS entry states five conjectures:

    (1) second column      T(n, 2)   = A000290(n - 1)          (squares)
    (2) diagonal           T(n, n)   = A000142(n - 1)          (factorials)
    (3) subdiagonal        T(n, n-1) = A125062(n - 1)
    (4) row sums           Sum_k T(n, k) = A193657(n - 1)
    (5) alternating sum    Sum_{k=1..n+3} (-1)^(n+k) T(n+3, k) = A000255(n)

This script rebuilds the triangle from the recurrence, compares it with the
published OEIS data, and checks all five conjectures numerically.
"""

from __future__ import annotations

# Published OEIS data (offset 0 for every list below).
A125062 = [
    1, 1, 4, 15, 68, 370, 2364, 17388, 144864, 1349136, 13894560,
    156831840, 1925527680,
]
A193657 = [
    1, 2, 7, 31, 165, 1031, 7423, 60621, 554249, 5611771, 62353011,
    754471433, 9876716941,
]
A000255 = [
    1, 1, 3, 11, 53, 309, 2119, 16687, 148329, 1468457, 16019531,
    190899411, 2467007773,
]
OEIS_ROWS = [
    [1],
    [1, 1],
    [1, 4, 2],
    [1, 9, 15, 6],
    [1, 16, 56, 68, 24],
    [1, 25, 150, 365, 370, 120],
    [1, 36, 330, 1338, 2634, 2364, 720],
    [1, 49, 637, 3871, 12439, 21196, 17388, 5040],
    [1, 64, 1120, 9520, 45184, 123736, 189440, 144864, 40320],
    [1, 81, 1836, 20790, 136512, 545859, 1326744, 1867932, 1349136, 362880],
]


def fact(n: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def a000255(n: int) -> int:
    """A000255: a(0)=a(1)=1, a(n) = n a(n-1) + (n-1) a(n-2)."""
    if n == 0:
        return 1
    prev2, prev1 = 1, 1  # a(0), a(1)
    for k in range(2, n + 1):
        prev2, prev1 = prev1, k * prev1 + (k - 1) * prev2
    return prev1


def build(nmax: int) -> list[list[int]]:
    """T[n][k] for 0 <= n <= nmax, 0 <= k <= nmax, straight from the definition."""
    T = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    for n in range(1, nmax + 1):
        T[n][1] = 1
        for k in range(2, n + 1):
            T[n][k] = (n - 1) * sum(T[m][k - 1] for m in range(1, n))
    return T


def main() -> int:
    nmax = 13
    T = build(nmax)

    # 0. the rebuilt triangle matches the published one
    for n, row in enumerate(OEIS_ROWS, start=1):
        assert T[n][1 : n + 1] == row, (n, T[n][1 : n + 1], row)
    print(f"triangle matches published rows 1..{len(OEIS_ROWS)}")

    # 1. second column = squares
    for n in range(1, nmax + 1):
        assert T[n][2] == (n - 1) ** 2, n
    print(f"(1) T(n,2) = (n-1)^2            for 1 <= n <= {nmax}")

    # 2. diagonal = factorials
    for n in range(1, nmax + 1):
        assert T[n][n] == fact(n - 1), n
    print(f"(2) T(n,n) = (n-1)!            for 1 <= n <= {nmax}")

    # 3. subdiagonal = A125062(n-1)
    for n in range(2, nmax + 1):
        assert T[n][n - 1] == A125062[n - 1], (n, T[n][n - 1], A125062[n - 1])
    print(f"(3) T(n,n-1) = A125062(n-1)    for 2 <= n <= {nmax}")

    # 4. row sums = A193657(n-1)
    rows = [sum(T[n][1 : n + 1]) for n in range(1, nmax + 1)]
    for n in range(1, nmax + 1):
        assert rows[n - 1] == A193657[n - 1], (n, rows[n - 1], A193657[n - 1])
    print(f"(4) row sums = A193657(n-1)    for 1 <= n <= {nmax}")

    # 5. alternating sum = A000255(n)
    alt = [sum((-1) ** (n + k) * T[n + 3][k] for k in range(1, n + 4)) for n in range(1, 10)]
    for n, value in enumerate(alt, start=1):
        assert value == A000255[n], (n, value, A000255[n])
    print(f"(5) alternating sum = A000255(n) for 1 <= n <= {len(alt)}")

    # --- the exact recurrences used in the proofs, on a larger range ---
    N = 120
    T = build(N)

    for n in range(2, N + 1):  # diagonal: D(n) = (n-1) D(n-1)
        assert T[n][n] == (n - 1) * T[n - 1][n - 1], n
    for n in range(3, N + 1):  # subdiagonal: b(n) = (n-1) b(n-1) + (n-1) (n-3)!
        assert T[n][n - 1] == (n - 1) * T[n - 1][n - 2] + (n - 1) * fact(n - 3), n
    print(f"diagonal and subdiagonal recurrences hold up to n = {N}")

    R = [0] * (N + 1)
    pref = 0
    for n in range(1, N + 1):  # row sums: R(n) = 1 + (n-1) (R(1)+...+R(n-1))
        R[n] = sum(T[n][1 : n + 1])
        if n >= 2:
            assert R[n] == 1 + (n - 1) * pref, n
        pref += R[n]
    for n in range(3, N + 1):  # R(n) = (n+1) R(n-1) - (n-2) R(n-2)
        assert R[n] == (n + 1) * R[n - 1] - (n - 2) * R[n - 2], n
    print(f"row-sum recurrences hold up to n = {N}")

    # A(n) = Sum_k (-1)^k T(n,k);  G(n) = (-1)^(n+1) A(n) = A000255(n-3)
    A = [0] * (N + 1)
    pref = 0
    for n in range(1, N + 1):
        A[n] = sum((-1) ** k * T[n][k] for k in range(1, n + 1))
        if n >= 2:  # A(n) = -1 - (n-1) (A(1)+...+A(n-1))
            assert A[n] == -1 - (n - 1) * pref, n
        pref += A[n]
    for n in range(4, N + 1):  # (n-2) A(n) + (n-1)(n-3) A(n-1) = 1
        assert (n - 2) * A[n] + (n - 1) * (n - 3) * A[n - 1] == 1, n
    for n in range(5, N + 1):  # A(n) = -(n-3) A(n-1) + (n-4) A(n-2)
        assert A[n] == -(n - 3) * A[n - 1] + (n - 4) * A[n - 2], n
    for n in range(4, N + 1):  # G(n) = (-1)^(n+1) A(n) = A000255(n-3)
        G = (-1) ** (n + 1) * A[n]
        assert G == a000255(n - 3), (n, G, a000255(n - 3))
    print(f"alternating-sum recurrences hold up to n = {N}")
    print("all checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
