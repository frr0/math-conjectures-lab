import ConjectureLab.OeisA394576.Proof

namespace ConjectureLab.OeisA394576

/-- **Hoang Xuan Thanh's Conjecture 1 (OEIS A394576, May 2026), proved.**

OEIS A394576:
> "a(n) is the smallest integer greater than a(n-1) that cannot be written as the sum of
>  three consecutive earlier terms, with a(1) = 1."
> "Conjecture 1: a(n) <= floor((4*n - 1) / 3) for all n >= 1." -/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ (4 * n - 1) / 3 :=
  conjecture_1_proof n hn

/-- **Hoang Xuan Thanh's Conjecture 2 (OEIS A394576, Sep 2026), proved.**

OEIS A394576:
> "Conjecture 2: For k >= 1, the maximal 'stable blocks' where a(n) = floor((4*n - 1) / 3)
>  are precisely the intervals [S(k), E(k)] with S(k) = (7 * 9^(k-1) + 1) / 8 and
>  E(k) = (15 * 9^(k-1) + 9) / 8, of length L(k) = 9^(k-1) + 2, bounded by d(n) = 1 on both
>  sides (except at n = 1), separated for k >= 2 by gaps [E(k-1) + 1, S(k) - 1] of length
>  G(k) = 6 * 9^(k-2) - 2." -/
theorem conjecture_2 (k : ℕ) (hk : 1 ≤ k) :
    S k ≤ E k ∧
    E k - S k + 1 = 9 ^ (k - 1) + 2 ∧
    (∀ n, S k ≤ n → n ≤ E k → a n = (4 * n - 1) / 3) ∧
    (2 ≤ k → d (S k - 1) = 1) ∧
    d (E k + 1) = 1 ∧
    (2 ≤ k → E (k - 1) + 1 ≤ S k - 1 ∧ S k - 1 - E (k - 1) = 6 * 9 ^ (k - 2) - 2) :=
  conjecture_2_proof k hk

/-- **Hoang Xuan Thanh's Conjecture 3 (OEIS A394576, Sep 2026), proved.**

OEIS A394576:
> "Conjecture 3: For all n >= 1, d(n) = floor((4*n - 1) / 3) - a(n) is in {0, 1}.
>  For every k >= 2, the word (d(n)) over the k-th gap [E(k-1) + 1, S(k) - 1] is exactly
>  X^{A_k} Y^{B_k} X^{C_k} (1), where X = (1, 0, 0), Y = (1, 1, 0),
>  A_k = (9^(k-2) - 1) / 4, B_k = 9^(k-2), C_k = 3 * (9^(k-2) - 1) / 4,
>  and the sum of its entries is 3 * 9^(k-2)." -/
theorem conjecture_3 :
    (∀ n, 1 ≤ n → d n = 0 ∨ d n = 1) ∧
    (∀ k, 2 ≤ k →
      (List.range (S k - 1 - E (k - 1))).map (fun i => d (E (k - 1) + 1 + i)) = gapWord k) ∧
    (∀ k, 2 ≤ k → (gapWord k).sum = 3 * 9 ^ (k - 2)) :=
  conjecture_3_proof

end ConjectureLab.OeisA394576
