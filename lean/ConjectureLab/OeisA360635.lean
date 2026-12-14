import ConjectureLab.OeisA360635.Proof

namespace ConjectureLab.OeisA360635

/-- **Stefano Spezia's conjecture (OEIS A360635, Feb 2023), proved.**

OEIS A360635:
> "a(n) is the smallest nonnegative integer that satisfies p(a(n)+1) - p(a(n)) >= n,
>  where p is the partition function A000041."
> "Conjecture: except for the values 2, 4 and 6, this sequence includes all the
>  nonnegative integers." -/
theorem spezia_conjecture (m : ℕ) :
    (∃ n : ℕ, a n = m) ↔ m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 6 :=
  spezia_conjecture_proof m

end ConjectureLab.OeisA360635
