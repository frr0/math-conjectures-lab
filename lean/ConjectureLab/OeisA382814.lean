import ConjectureLab.OeisA382814.Proof

namespace ConjectureLab.OeisA382814

/-- **Peter Kagey's equality conjecture (OEIS A382814, Apr 2025), proved.**

OEIS A382814:
> "Number of nachos that the first player gets when playing the 'Fibonachos' game
>  starting with n nachos."
> "Conjecture: a(n) = n/2 if and only if n is in {2, 8, 10, 32}." -/
theorem kagey_equality_conjecture (n : ℕ) (hn : 1 ≤ n) :
    2 * a n = n ↔ n = 2 ∨ n = 8 ∨ n = 10 ∨ n = 32 :=
  kagey_equality_conjecture_proof n hn

/-- **Peter Kagey's sign conjecture (OEIS A382814, Apr 2025), proved.**

OEIS A382814:
> "Conjecture: For n > 32, a(n) > n/2 if and only if F(m)-1 <= n <= F(m+1)-2
>  for some odd integer m, where F(n) = A000045(n)." -/
theorem kagey_sign_conjecture (n : ℕ) (hn : 32 < n) :
    2 * a n > n ↔ ∃ m : ℕ, Odd m ∧ Nat.fib m - 1 ≤ n ∧ n ≤ Nat.fib (m + 1) - 2 :=
  kagey_sign_conjecture_proof n hn

end ConjectureLab.OeisA382814
