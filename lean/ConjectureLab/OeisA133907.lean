import ConjectureLab.OeisA133907.Defs
import ConjectureLab.OeisA133907.Proof

/-!
# OEIS A133907 — Ordowski's conjecture (frozen, author-approved statement)

For every `n ≥ 1`, the least prime `p` with `binomial(n+p, p) mod p = 1` (A133907)
equals the least prime `p` with `Sum_{k=1..n} k^(p-1) ≡ n (mod p)`; consequently
`a(n) ≥ A317358(n)`.
-/

namespace ConjectureLab.OeisA133907

/-- Ordowski (2018), conjecture in OEIS A133907, including its stated consequence. -/
theorem conjecture (n : ℕ) (hn : 1 ≤ n) : a n = b n ∧ A317358 n ≤ a n := by
  exact conjecture_proof n hn

end ConjectureLab.OeisA133907
