#!/usr/bin/env python3
"""Explore OEIS A394576 and verify Conjectures 1, 2, 3 empirically."""

import argparse
from collections import deque


def generate_a394576(limit: int) -> tuple[list[int], list[int]]:
    """Return (a, s) where a[1..limit] are terms of A394576 and s[m] = a[m]+a[m+1]+a[m+2]."""
    a = [0] * (limit + 1)
    s = [0] * (limit + 1)
    forbidden = set()
    # Keep a pointer/queue of generated sums; since a is strictly increasing,
    # s[m] is strictly increasing, so we only need a set or a deque!
    q: deque[int] = deque()
    cur = 0
    for n in range(1, limit + 1):
        cur += 1
        while q and q[0] < cur:
            q.popleft()
        while q and q[0] == cur:
            q.popleft()
            cur += 1
        a[n] = cur
        if n >= 3:
            val = a[n - 2] + a[n - 1] + a[n]
            s[n - 2] = val
            q.append(val)
    return a, s


def expected_d_word(k: int) -> list[int]:
    """Expected d(n) = floor((4n-1)/3) - a(n) in gap k (k >= 2)."""
    p = 9 ** (k - 2)
    a_k = (p - 1) // 4
    b_k = p
    c_k = 3 * (p - 1) // 4
    return [1, 0, 0] * a_k + [1, 1, 0] * b_k + [1, 0, 0] * c_k + [1]


def S(k: int) -> int:
    return (7 * 9 ** (k - 1) + 1) // 8


def E(k: int) -> int:
    return (15 * 9 ** (k - 1) + 9) // 8


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=200000)
    args = parser.parse_args()

    a, s = generate_a394576(args.limit)
    print("First 25 terms:", a[1:26])

    # Check Conjecture 1
    c1_violations = [n for n in range(1, args.limit + 1) if a[n] > (4 * n - 1) // 3]
    print(f"Conjecture 1 violations up to n={args.limit}: {len(c1_violations)}")

    # Check Conjectures 2 & 3 for all k with E(k) <= limit
    k = 1
    while E(k) <= args.limit:
        sk, ek = S(k), E(k)
        # Check stable block k
        d_stable = [(4 * n - 1) // 3 - a[n] for n in range(sk, ek + 1)]
        stable_ok = all(x == 0 for x in d_stable)
        # Check boundary just before and after
        before_d = (4 * (sk - 1) - 1) // 3 - a[sk - 1] if sk > 1 else None
        after_d = (4 * (ek + 1) - 1) // 3 - a[ek + 1] if ek + 1 <= args.limit else None
        gap_ok = True
        if k >= 2:
            g_start = E(k - 1) + 1
            g_end = sk - 1
            d_gap = [(4 * n - 1) // 3 - a[n] for n in range(g_start, g_end + 1)]
            exp = expected_d_word(k)
            gap_ok = d_gap == exp
        print(
            f"k={k}: S={sk}, E={ek}, L={ek - sk + 1} | "
            f"stable_ok={stable_ok}, before_d={before_d}, after_d={after_d}, gap_ok={gap_ok}"
        )
        k += 1

    # Analyze the forbidden sums s(m) = a(m)+a(m+1)+a(m+2) vs skipped integers
    print("\n--- Forbidden sums s(m) by region (k=1..4) ---")
    for kk in range(1, 5):
        sk, ek = S(kk), E(kk)
        print(
            f"Stable block {kk}: n in [{sk}, {ek}], a(n) in [{a[sk]}, {a[ek]}]"
        )
        if kk >= 2:
            g_start, g_end = E(kk - 1) + 1, sk - 1
            print(
                f"  Gap {kk}: n in [{g_start}, {g_end}], a(n) in [{a[g_start]}, {a[g_end]}]"
            )
            # Find which m produce forbidden sums in [a[g_start], a[g_end]]
            # and in [a[sk], a[ek]]
            ms_gap = [m for m in range(1, g_end) if a[g_start] <= s[m] <= a[g_end]]
            ms_stb = [m for m in range(1, ek) if a[sk] <= s[m] <= a[ek]]
            print(
                f"  s(m) landing in Gap {kk}: m in [{ms_gap[0]}..{ms_gap[-1]}] "
                f"(count={len(ms_gap)}), residues mod 4: {sorted(set(s[m] % 4 for m in ms_gap))}"
            )
            print(
                f"  s(m) landing in Stable {kk}: m in [{ms_stb[0]}..{ms_stb[-1]}] "
                f"(count={len(ms_stb)}), residues mod 4: {sorted(set(s[m] % 4 for m in ms_stb))}"
            )


if __name__ == "__main__":
    main()
