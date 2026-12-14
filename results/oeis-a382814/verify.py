"""Fast deterministic verifier for OEIS A382814 (Fibonachos conjectures)."""

from __future__ import annotations


def fib_upto(limit: int) -> list[int]:
    fibs = [0, 1]
    while fibs[-1] <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    return fibs


def a382814(n: int, fibs: list[int]) -> int:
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
    N = 5000
    fibs = fib_upto(N + 10)
    vals = [0] + [a382814(n, fibs) for n in range(1, N + 1)]
    D = [2 * vals[n] - n for n in range(N + 1)]

    # 1. Verify published OEIS A382814 prefix (first 36 terms)
    expected_prefix = [
        1, 1, 2, 3, 3, 4, 3, 4, 4, 5, 6, 8, 8, 9, 9, 9, 10, 10, 12, 8,
        9, 9, 10, 11, 11, 12, 11, 12, 12, 13, 14, 16, 21, 21, 22, 22,
    ]
    assert vals[1 : 1 + len(expected_prefix)] == expected_prefix

    # 2. Verify base cases of the inductive bound |D(n)| <= F(m-2) - 2 for m = 8, 9
    assert all(abs(D[n]) <= fibs[6] - 2 for n in range(fibs[8]))  # m=8: n < 21, |D(n)| <= 6
    assert all(abs(D[n]) <= fibs[7] - 2 for n in range(fibs[9]))  # m=9: n < 34, |D(n)| <= 11

    # 3. Verify exact equality set for 1 <= n <= 32
    assert [n for n in range(1, 33) if D[n] == 0] == [2, 8, 10, 32]

    # 4. Verify recurrence and both conjectures for all 1 <= n <= N
    m = 3
    for n in range(1, N + 1):
        while n > fibs[m + 1] - 2:
            m += 1
        assert fibs[m] - 1 <= n <= fibs[m + 1] - 2
        k = m - 2
        r = n - (fibs[m] - 1)
        expected_d = ((-1) ** (k - 1) * fibs[k - 1] + 1) + ((-1) ** k) * D[r]
        assert D[n] == expected_d
        if n > 32:
            assert D[n] != 0
            if m % 2 == 1:
                assert D[n] >= 3
            else:
                assert D[n] <= -1

    print(f"Verified OEIS A382814 base cases, recurrence, and both conjectures for 1 <= n <= {N}.")


if __name__ == "__main__":
    main()
