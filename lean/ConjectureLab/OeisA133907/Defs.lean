import Mathlib

/-!
# OEIS A133907 — definitions (frozen, author-approved)

Source: OEIS A133907 (%N) and A317358 (%N); conjecture by Thomas Ordowski
(OEIS A133907 comment, Jul 29 2018). Offsets 1.
-/

namespace ConjectureLab.OeisA133907

/-- OEIS A133907: least prime `p` such that `binomial(n+p, p) mod p = 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (n + p).choose p % p = 1}

/-- Least prime `p` such that `Sum_{k=1..n} k^(p-1) ≡ n (mod p)` (Ordowski's characterization). -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (∑ k in Finset.Icc 1 n, k ^ (p - 1)) % p = n % p}

/-- OEIS A317358: least `k > 1` such that `Sum_{j=1..n} j^(k-1) ≡ n (mod k)`. -/
noncomputable def A317358 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ (∑ j in Finset.Icc 1 n, j ^ (k - 1)) % k = n % k}

end ConjectureLab.OeisA133907
