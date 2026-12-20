#!/usr/bin/env python3
"""Deterministic verifier for OEIS A398180 (Mats Granvik, Aug 29 2026).

Checks, without heuristics:
1. The triangle rebuilt from the OEIS recurrence matches every published row
   of A398180 (rows 1..10).
2. The published prefixes of A125062, A193657 and A000255 satisfy the
   recurrences recorded in their OEIS entries (which are the definitions used
   in the Lean formalization), and the closed forms used in the proofs hold.
3. All five conjectures of A398180 hold on the verified range.
4. The three key structural recurrences used in the Lean proofs hold up to
   n = 200 for the rebuilt triangle (diagonal, subdiagonal, row sums) and the
   alternating sums.
"""

from __future__ import annotations

from functools import lru_cache

# Published OEIS data (offset 0 for every list below).
# A002627: 0, 1, 3, 10, 41, 206, 1237, 8660, ...
A002627 = [
    0, 1, 3, 10, 41, 206, 1237, 8660, 69281, 623530, 6235301, 68588312,
    823059745, 10699776686,
]
# A125062: 1, 1, 4, 15, 68, 370, 2364, 17388, 144864, 1349136, ...
A125062 = [
    1, 1, 4, 15, 68, 370, 2364, 17388, 144864, 1349136, 13894560,
    156831840, 1925527680,
]
# A193657: 1, 2, 7, 31, 165, 1031, 7423, 60621, 554249, 5611771, ...
A193657 = [
    1, 2, 7, 31, 165, 1031, 7423, 60621, 554249, 5611771, 62353011,
    754471433, 9876716941,
]
# A000255: 1, 1, 3, 11, 53, 309, 2119, 16687, 148329, 1468457, ...
A000255 = [
    1, 1, 3, 11, 53, 309, 2119, 16687, 148329, 1468457, 16019531,
    190899411, 2467007773,
]
# A398180 rows, read by rows starting at n = 1 (published `data` field).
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


@lru_cache(maxsize=None)
def a125062(n: int) -> int:
    """Recurrence recorded in OEIS A125062."""
    if n < 4:
        return [1, 1, 4, 15][n]
    return (
        2 * (n - 1) * a125062(n - 1)
        - (n * n - 4 * n + 5) * a125062(n - 2)
        - (n - 3) * (n - 2) * a125062(n - 3)
    )


@lru_cache(maxsize=None)
def a193657(n: int) -> int:
    """Recurrence recorded in OEIS A193657."""
    if n == 0:
        return 1
    if n == 1:
        return 2
    return (n + 2) * a193657(n - 1) - (n - 1) * a193657(n - 2)


@lru_cache(maxsize=None)
def a000255(n: int) -> int:
    """Recurrence recorded in OEIS A000255."""
    if n < 2:
        return 1
    return n * a000255(n - 1) + (n - 1) * a000255(n - 2)


def build(nmax: int) -> list[list[int]]:
    """T[n][k] straight from the OEIS definition; T[n][k] = 0 for k > n."""
    T = [[0] * (nmax + 1) for _ in range(nmax + 1)]
    for n in range(1, nmax + 1):
        T[n][1] = 1
        for k in range(2, n + 1):
            T[n][k] = (n - 1) * sum(T[m][k - 1] for m in range(1, n))
    return T


def main() -> int:
    # 1. Triangle matches published OEIS data.
    nmax = len(OEIS_ROWS)
    T = build(nmax)
    for n, row in enumerate(OEIS_ROWS, start=1):
        assert T[n][1 : n + 1] == row, (n, T[n][1 : n + 1], row)
    print(f"triangle matches published rows 1..{nmax}")

    # 2. Published prefixes match the recurrences used in Lean, plus the
    #    closed forms used in the proofs.
    for n in range(1, len(A002627)):
        assert A002627[n] == n * A002627[n - 1] + 1, ("A002627", n)
    for n in range(len(A193657)):
        assert A193657[n] == A002627[n + 1] - A002627[n], ("A193657 first diff", n)
    for i, value in enumerate(A125062):
        assert a125062(i) == value, ("A125062", i, a125062(i), value)
    for i, value in enumerate(A193657):
        assert a193657(i) == value, ("A193657", i, a193657(i), value)
    for i, value in enumerate(A000255):
        assert a000255(i) == value, ("A000255", i, a000255(i), value)
    for n in range(4, len(A125062)):
        assert a125062(n) == n * a125062(n - 1) + n * fact(n - 2), n
    print("published prefixes satisfy the OEIS recurrences and the closed forms")

    # 3. The five conjectures on the verified range.
    N = 200
    T = build(N)
    for n in range(1, N + 1):
        assert T[n][2] == (n - 1) ** 2, ("(1)", n)
        assert T[n][n] == fact(n - 1), ("(2)", n)
        assert sum(T[n][1 : n + 1]) == a193657(n - 1), ("(4)", n)
    for n in range(2, N + 1):
        assert T[n][n - 1] == a125062(n - 1), ("(3)", n)
    for n in range(N - 2):
        alt = sum((-1) ** (n + k) * T[n + 3][k] for k in range(1, n + 4))
        assert alt == a000255(n), ("(5)", n, alt, a000255(n))
    print(f"all five conjectures hold for rows 1..{N}")

    # 4. The exact structural recurrences used in the Lean proofs.
    A = [0] * (N + 1)
    pref = 0
    for n in range(1, N + 1):
        if n >= 2:
            assert T[n][n] == (n - 1) * T[n - 1][n - 1], n
        if n >= 3:
            assert T[n][n - 1] == (n - 1) * T[n - 1][n - 2] + (n - 1) * fact(n - 3), n
        R = sum(T[n][1 : n + 1])
        if n >= 2:
            assert R == 1 + (n - 1) * pref, n
        if n >= 3:
            assert R == (n + 1) * sum(T[n - 1][1 : n]) - (n - 2) * sum(T[n - 2][1 : n - 1]), n
        pref += R
        A[n] = sum((-1) ** k * T[n][k] for k in range(1, n + 1))
    for n in range(5, N + 1):
        assert A[n] == -(n - 3) * A[n - 1] + (n - 4) * A[n - 2], n
    for n in range(4, N + 1):
        assert (-1) ** (n + 1) * A[n] == a000255(n - 3), n
    print(f"structural recurrences hold up to n = {N}")
    print("all checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
