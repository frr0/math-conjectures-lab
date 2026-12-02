#!/usr/bin/env python3
"""Exploration for OEIS A133907 (Ordowski's conjecture, 2018).

For each prime p and n >= 1 we compare
  (A) binomial(n+p, p) mod p == 1
  (B) sum_{k=1..n} k^(p-1) == n (mod p)
  (C) p divides floor(n/p)
and print the residues predicted by Lucas / Fermat: C(n+p,p) = n//p + 1 and
sum = n - n//p (mod p).
"""
from math import comb


def primes_upto(m: int) -> list[int]:
    sieve = bytearray([1]) * (m + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(m**0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(m + 1) if sieve[i]]


if __name__ == "__main__":
    for p in primes_upto(13):
        for n in range(1, 60):
            binres = comb(n + p, p) % p
            sumres = sum(pow(k, p - 1, p) for k in range(1, n + 1)) % p
            assert binres == (n // p + 1) % p, (p, n)
            assert sumres == (n - n // p) % p, (p, n)
            assert (binres == 1 % p) == (sumres == n % p) == ((n // p) % p == 0), (p, n)
    print("Lucas/Fermat residue formulas and the three-way equivalence hold for p <= 13, n < 60.")
