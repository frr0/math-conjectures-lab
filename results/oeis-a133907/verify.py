#!/usr/bin/env python3
"""Deterministic finite check of Ordowski's A133907 conjecture for n <= 300.
The full statement is proved in README.md and Lean (lean/ConjectureLab/OeisA133907.lean)."""
from math import comb

N = 300
DATA = [2, 3, 5, 2, 2, 7, 11, 2, 2, 3, 3, 2, 2, 17, 17, 2, 2, 3, 3, 2, 2, 23, 29, 2, 2, 5, 3, 2, 2, 31, 37]


def is_prime(m: int) -> bool:
    return m >= 2 and all(m % d for d in range(2, int(m**0.5) + 1))


def least(pred, start: int = 2) -> int:
    k = start
    while not pred(k):
        k += 1
    return k


def s(n: int, m: int) -> int:
    return sum(pow(j, m - 1, m) for j in range(1, n + 1)) % m


for n in range(1, N + 1):
    a = least(lambda p: is_prime(p) and comb(n + p, p) % p == 1)
    b = least(lambda p: is_prime(p) and s(n, p) == n % p)
    c = least(lambda k: s(n, k) == n % k)  # A317358: least k > 1
    assert a == b, f"a({n})={a} != b({n})={b}"
    assert c <= a, f"A317358({n})={c} > a({n})={a}"
    if n <= len(DATA):
        assert a == DATA[n - 1], f"a({n})={a} disagrees with OEIS data {DATA[n - 1]}"
print(f"OK: a(n) = b(n) and A317358(n) <= a(n) for 1 <= n <= {N}; matches OEIS data for n <= {len(DATA)}.")
