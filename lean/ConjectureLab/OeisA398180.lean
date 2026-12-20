import ConjectureLab.OeisA398180.Proof

/-!
# OEIS A398180 — Mats Granvik's triangle

[Mats Granvik, Aug 29 2026](https://oeis.org/A398180):

> Triangle read by rows. `T(n, 1) = 1`.
> `T(n, k) = (n-1) * Sum_{i=1 .. n-1} T(n-i, k-1)`.

> Conjectures: `A000142` = diagonal, `A125062` = one step below the diagonal,
> `A000290` = second column, `A193657(n)` = row sums of row n,
> `A000255(n) = Sum_{k=1 .. n + 3} T(n + 3, k) * (-1)^(n + k)`.

All five conjectures are proved here, with complete proofs in
`ConjectureLab.OeisA398180.Proof`.  The triangle starts at row `n = 1`, while
the referenced OEIS sequences (`A000142`, `A000290`, `A125062`, `A193657`,
`A000255`) have offset `0`; the statements below make the row shifts explicit.

`A193657` is defined by its OEIS name "First difference of A002627" (with
`A002627` defined by its OEIS name), and `A000255` by the recurrence in its
OEIS name.  `A125062` has only a combinatorial OEIS name, "Number of
increasing trees with hills of height 1", which the entry does not define
formally; it is represented by the recurrence recorded in its OEIS FORMULA
section, so `a125062_subdiagonal` is conditional on that representation.
-/

namespace ConjectureLab.OeisA398180

open Finset

/-- **OEIS A398180, Conjecture 1 (`A000142 = diagonal`).**
The diagonal of the triangle is the factorial numbers `A000142`:
`T(n, n) = (n - 1)!` for `n >= 1`. -/
theorem a000142_diagonal (n : ℕ) (hn : 1 ≤ n) : T n n = (n - 1).factorial :=
  diagonal n hn

/-- **OEIS A398180, Conjecture 2 (`A125062 = one step below the diagonal`).**
One step below the diagonal is `A125062`:
`T(n + 1, n) = A125062(n)` for `n >= 1`, where `A125062` is represented by
the recurrence recorded in its OEIS FORMULA section (the equivalence with the
combinatorial OEIS name is not formalized). -/
theorem a125062_subdiagonal (n : ℕ) (hn : 1 ≤ n) :
    ((T (n + 1) n : ℕ) : ℤ) = a125062 n :=
  subdiagonal n hn

/-- **OEIS A398180, Conjecture 3 (`A000290 = second column`).**
The second column is the squares `A000290`:
`T(n, 2) = (n - 1)^2 = A000290(n - 1)` for `n >= 1`. -/
theorem a000290_second_column (n : ℕ) (hn : 1 ≤ n) : T n 2 = (n - 1) ^ 2 :=
  second_column n hn

/-- **OEIS A398180, Conjecture 4 (`A193657 = row sums`).**
The row sums are `A193657`: `Sum_{k=1..n} T(n, k) = A193657(n - 1)` for
`n >= 1`, where `A193657` is the first difference of `A002627` (both defined
by their OEIS names). -/
theorem a193657_row_sums (n : ℕ) (hn : 1 ≤ n) :
    ((rowSum n : ℕ) : ℤ) = a193657 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using row_sums m

/-- **OEIS A398180, Conjecture 5 (`A000255 = alternating sum`).**
For all `n >= 0`,
`A000255(n) = Sum_{k=1..n+3} T(n + 3, k) * (-1)^(n + k)`. -/
theorem a000255_alternating_sum (n : ℕ) :
    a000255 n
      = ∑ j ∈ range (n + 3), (-1 : ℤ) ^ (n + (j + 1)) * (T (n + 3) (j + 1) : ℤ) :=
  alternating_sum n

end ConjectureLab.OeisA398180
