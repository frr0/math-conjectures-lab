import Mathlib

/-!
# OEIS A398180

Triangle of Mats Granvik (OEIS A398180, Aug 29 2026):

    T(n, 1) = 1,
    T(n, k) = (n - 1) * Sum_{i=1..n-1} T(n - i, k - 1)   (k >= 2),

with the convention `T(n, k) = 0` for `k > n`.  The OEIS entry states five
conjectures:

1. the second column is the squares `A000290`,
2. the diagonal is the factorials `A000142`,
3. one step below the diagonal is `A125062`,
4. the row sums are `A193657`,
5. `Sum_{k=1..n+3} (-1)^(n+k) T(n+3, k) = A000255(n)`.

All five are proved in this module (the main statements are exposed in
`ConjectureLab.OeisA398180`).  `A000255` is defined by the recurrence in its
OEIS NAME, and `A193657` is defined by its OEIS NAME "First difference of
A002627" (with `A002627` defined by the recurrence in its OEIS NAME).
`A125062` is only described in OEIS by the combinatorial name "Number of
increasing trees with hills of height 1" without a formal definition in the
entry; here it is represented by the recurrence recorded in its OEIS FORMULA
section, and the equivalence with the combinatorial name is not formalized.
-/

namespace ConjectureLab.OeisA398180

open Finset

/-- Prefix sums: `pref f m = f 1 + f 2 + ... + f m`. -/
def pref (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => pref f m + f (m + 1)

@[simp] lemma pref_zero (f : ℕ → ℕ) : pref f 0 = 0 := rfl

@[simp] lemma pref_succ (f : ℕ → ℕ) (m : ℕ) :
    pref f (m + 1) = pref f m + f (m + 1) := rfl

lemma pref_eq_sum (f : ℕ → ℕ) (m : ℕ) :
    pref f m = ∑ j ∈ range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pref_succ, ih, sum_range_succ]

/-- Column `k` of the triangle: `col k n = T(n, k)`. -/
def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 0
  | 1, _ + 1 => 1
  | k + 2, n => (n - 1) * pref (col (k + 1)) (n - 1)

/-- The triangle of OEIS A398180: `T n k` is entry `k` of row `n`. -/
def T (n k : ℕ) : ℕ := col k n

@[simp] lemma col_zero (n : ℕ) : col 0 n = 0 := rfl

@[simp] lemma col_one_zero : col 1 0 = 0 := rfl

@[simp] lemma col_one_succ (n : ℕ) : col 1 (n + 1) = 1 := rfl

@[simp] lemma col_succ_succ (k n : ℕ) :
    col (k + 2) n = (n - 1) * pref (col (k + 1)) (n - 1) := rfl

lemma pref_col_one (m : ℕ) : pref (col 1) m = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pref_succ, ih, col_one_succ]

/-- Columns vanish above the diagonal. -/
lemma col_eq_zero_of_lt : ∀ (k m : ℕ), m < k → col k m = 0
  | 0, m, h => by omega
  | 1, m, h => by
      have hm : m = 0 := by omega
      subst hm
      rfl
  | k + 2, m, h => by
      rw [col_succ_succ]
      have hpref : pref (col (k + 1)) (m - 1) = 0 := by
        rw [pref_eq_sum]
        refine sum_eq_zero ?_
        intro j hj
        have hj' : j + 1 < k + 1 := by
          simp only [mem_range] at hj
          omega
        exact col_eq_zero_of_lt (k + 1) (j + 1) hj'
      rw [hpref, mul_zero]

/-- If `f` vanishes on `1 <= j < m`, its prefix sum at `m` is just `f m`. -/
lemma pref_eq_last (f : ℕ → ℕ) : ∀ m, 1 ≤ m →
    (∀ j, 1 ≤ j → j < m → f j = 0) → pref f m = f m
  | 0, hm, _ => by omega
  | m + 1, _hm, h => by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · subst hm0
        simp
      · rw [pref_succ, pref_eq_last f m hpos (fun j hj hjm => h j hj (by omega)),
          h m hpos (by omega), zero_add]

/-- Conjecture (1): the second column is the squares. -/
theorem second_column (n : ℕ) (_h : 1 ≤ n) : T n 2 = (n - 1) ^ 2 := by
  have h2 : (2 : ℕ) = 0 + 2 := rfl
  rw [T, h2, col_succ_succ, pref_col_one]
  ring

/-- Conjecture (2): the diagonal is the factorials. -/
theorem diagonal : ∀ n, 1 ≤ n → T n n = (n - 1).factorial
  | 0, h => by omega
  | 1, _ => by simp [T]
  | n + 2, _ => by
      have hstep : T (n + 2) (n + 2) = (n + 1) * T (n + 1) (n + 1) := by
        show col (n + 2) (n + 2) = (n + 1) * col (n + 1) (n + 1)
        rw [col_succ_succ]
        have hpref : pref (col (n + 1)) (n + 1) = col (n + 1) (n + 1) :=
          pref_eq_last (col (n + 1)) (n + 1) (by omega)
            (fun j _ hjm => col_eq_zero_of_lt (n + 1) j hjm)
        have hsub : n + 2 - 1 = n + 1 := by omega
        rw [hsub, hpref]
      rw [hstep, diagonal (n + 1) (by omega)]
      have h1 : n + 1 - 1 = n := by omega
      have h2 : n + 2 - 1 = n + 1 := by omega
      rw [h1, h2, Nat.factorial_succ]

/-- OEIS A125062 (offset 0), represented by the recurrence recorded in its
OEIS FORMULA section: `a(0) = a(1) = 1`, `a(2) = 4`, `a(3) = 15`, and for
`n >= 4`
`a(n) = 2(n-1)a(n-1) - (n^2 - 4n + 5)a(n-2) - (n-3)(n-2)a(n-3)`.
(The OEIS NAME is the combinatorial class "Number of increasing trees with
hills of height 1", which the entry does not define formally; the equivalence
with this recurrence is not formalized.) -/
def a125062 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | 3 => 15
  | n + 4 =>
      (2 : ℤ) * ((n : ℤ) + 3) * a125062 (n + 3)
        - ((n : ℤ) ^ 2 + 4 * (n : ℤ) + 5) * a125062 (n + 2)
        - ((n : ℤ) + 1) * ((n : ℤ) + 2) * a125062 (n + 1)

/-- The sequence `A125062` also satisfies the first-order recurrence
`a(n) = n * a(n-1) + n * (n-2)!` for `n >= 4`. -/
lemma a125062_step (n : ℕ) (h : 4 ≤ n) :
    a125062 n = (n : ℤ) * a125062 (n - 1) + (n : ℤ) * ((n - 2).factorial : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [a125062, Nat.factorial]
    · -- write n = m + 6
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have d5 : m + 6 - 1 = m + 5 := by omega
      have d6 : m + 6 - 2 = m + 4 := by omega
      rw [d5, d6]
      -- the defining recurrence for `a (m + 6)`
      have rec : a125062 (m + 6) =
          (2 : ℤ) * ((m : ℤ) + 5) * a125062 (m + 5)
            - (((m : ℤ) + 2) ^ 2 + 4 * ((m : ℤ) + 2) + 5) * a125062 (m + 4)
            - ((m : ℤ) + 3) * ((m : ℤ) + 4) * a125062 (m + 3) := by
        have h6 : m + 6 = (m + 2) + 4 := by omega
        rw [h6]
        simp only [a125062]
        have a1 : (m + 2) + 3 = m + 5 := by omega
        have a2 : (m + 2) + 2 = m + 4 := by omega
        have a3 : (m + 2) + 1 = m + 3 := by omega
        simp only [a1, a2, a3]
        push_cast
        ring
      -- the induction hypotheses, normalised
      have e1 : a125062 (m + 5) =
          ((m + 5 : ℕ) : ℤ) * a125062 (m + 4) + ((m + 5 : ℕ) : ℤ) * ((m + 3).factorial : ℤ) := by
        have h' := ih (m + 5) (by omega) (by omega : 4 ≤ m + 5)
        have d1 : m + 5 - 1 = m + 4 := by omega
        have d2 : m + 5 - 2 = m + 3 := by omega
        rw [d1, d2] at h'
        exact h'
      have e2 : a125062 (m + 4) =
          ((m + 4 : ℕ) : ℤ) * a125062 (m + 3) + ((m + 4 : ℕ) : ℤ) * ((m + 2).factorial : ℤ) := by
        have h' := ih (m + 4) (by omega) (by omega : 4 ≤ m + 4)
        have d3 : m + 4 - 1 = m + 3 := by omega
        have d4 : m + 4 - 2 = m + 2 := by omega
        rw [d3, d4] at h'
        exact h'
      rw [rec, e1, e2]
      -- factorial reductions
      have f1 : ((m + 4).factorial : ℤ) = ((m + 4 : ℕ) : ℤ) * ((m + 3).factorial : ℤ) := by
        have h' := Nat.factorial_succ (m + 3)
        have h4 : m + 3 + 1 = m + 4 := by omega
        rw [h4] at h'
        exact_mod_cast h'
      have f2 : ((m + 3).factorial : ℤ) = ((m + 3 : ℕ) : ℤ) * ((m + 2).factorial : ℤ) := by
        have h' := Nat.factorial_succ (m + 2)
        have h3 : m + 2 + 1 = m + 3 := by omega
        rw [h3] at h'
        exact_mod_cast h'
      rw [f1, f2]
      push_cast
      ring

/-- Recurrence of the subdiagonal: `T(k+3, k+2) = (k+2) T(k+2, k+1) + (k+2) k!`. -/
lemma subdiag_step (k : ℕ) :
    T (k + 3) (k + 2) = (k + 2) * T (k + 2) (k + 1) + (k + 2) * k.factorial := by
  show col (k + 2) (k + 3)
      = (k + 2) * col (k + 1) (k + 2) + (k + 2) * k.factorial
  rw [col_succ_succ]
  have h3 : k + 3 - 1 = k + 2 := by omega
  rw [h3]
  have h2 : k + 2 = (k + 1) + 1 := by omega
  rw [h2, pref_succ]
  have hp : pref (col (k + 1)) (k + 1) = col (k + 1) (k + 1) :=
    pref_eq_last (col (k + 1)) (k + 1) (by omega)
      (fun j _ hjm => col_eq_zero_of_lt (k + 1) j hjm)
  rw [hp]
  have hd : col (k + 1) (k + 1) = k.factorial := diagonal (k + 1) (by omega)
  rw [hd]
  ring

/-- Conjecture (3): one step below the diagonal is `A125062`. -/
theorem subdiagonal : ∀ n, 1 ≤ n → ((T (n + 1) n : ℕ) : ℤ) = a125062 n
  | 0, h => by omega
  | 1, _ => by norm_num [T, a125062]
  | 2, _ => by norm_num [T, a125062]
  | 3, _ => by norm_num [T, a125062]
  | n + 4, _ => by
      have hstep := subdiag_step (n + 2)
      calc ((T ((n + 4) + 1) (n + 4) : ℕ) : ℤ)
          = ((T (n + 5) (n + 4) : ℕ) : ℤ) := rfl
        _ = ((n + 4 : ℕ) : ℤ) * ((T (n + 4) (n + 3) : ℕ) : ℤ)
              + ((n + 4 : ℕ) : ℤ) * ((n + 2).factorial : ℤ) := by
              exact_mod_cast hstep
        _ = ((n + 4 : ℕ) : ℤ) * a125062 (n + 3)
              + ((n + 4 : ℕ) : ℤ) * ((n + 2).factorial : ℤ) := by
              rw [show ((T (n + 4) (n + 3) : ℕ) : ℤ) = a125062 (n + 3) from
                subdiagonal (n + 3) (by omega)]
        _ = a125062 (n + 4) := (a125062_step (n + 4) (by omega)).symm

/-- Row sums of the triangle: `rowSum n = T(n,1) + ... + T(n,n)`. -/
def rowSum (n : ℕ) : ℕ := ∑ k ∈ range n, T n (k + 1)

/-- Column recursion with the sum over the previous column made explicit. -/
lemma T_succ (n k : ℕ) :
    T n (k + 2) = (n - 1) * ∑ i ∈ range (n - 1), T (i + 1) (k + 1) := by
  show col (k + 2) n = (n - 1) * ∑ i ∈ range (n - 1), col (k + 1) (i + 1)
  rw [col_succ_succ, pref_eq_sum]

/-- Above the diagonal the triangle vanishes, so a sum over a larger range
still equals the row sum. -/
lemma sum_range_rowSum {i m : ℕ} (him : i < m) :
    ∑ k ∈ range m, T (i + 1) (k + 1) = rowSum (i + 1) := by
  rw [show m = (i + 1) + (m - (i + 1)) from by omega, sum_range_add]
  have hzero : ∑ x ∈ range (m - (i + 1)), T (i + 1) (i + 1 + x + 1) = 0 := by
    refine sum_eq_zero ?_
    intro x _
    exact col_eq_zero_of_lt (i + 1 + x + 1) (i + 1) (by omega)
  rw [hzero, add_zero]
  rfl

/-- The row sums satisfy `R(n) = 1 + (n-1) (R(1) + ... + R(n-1))`. -/
lemma rowSum_eq (n : ℕ) (h : 1 ≤ n) :
    rowSum n = 1 + (n - 1) * pref rowSum (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold rowSum
  rw [sum_range_succ']
  have h1 : T (m + 1) (0 + 1) = 1 := by
    show col 1 (m + 1) = 1
    exact col_one_succ m
  rw [h1]
  have h2 : ∀ k, T (m + 1) (k + 2) = m * ∑ i ∈ range m, T (i + 1) (k + 1) := by
    intro k
    have := T_succ (m + 1) k
    simpa using this
  simp_rw [h2]
  rw [← mul_sum, sum_comm]
  have hcongr : ∑ i ∈ range m, ∑ k ∈ range m, T (i + 1) (k + 1)
      = ∑ i ∈ range m, rowSum (i + 1) := by
    apply sum_congr rfl
    intro i hi
    exact sum_range_rowSum (by simpa using hi)
  rw [hcongr, show m + 1 - 1 = m from by omega, pref_eq_sum]
  simp only [rowSum]
  ring

/-- The prefix sums of the row sums satisfy `Q(n+1) = 1 + (n+1) Q(n)`. -/
lemma pref_rowSum_step (m : ℕ) :
    ((pref rowSum (m + 1) : ℕ) : ℤ)
      = 1 + ((m : ℤ) + 1) * ((pref rowSum m : ℕ) : ℤ) := by
  rw [pref_succ]
  push_cast
  have hR := rowSum_eq (m + 1) (by omega)
  have d : m + 1 - 1 = m := by omega
  rw [d] at hR
  have hRz : ((rowSum (m + 1) : ℕ) : ℤ)
      = 1 + (m : ℤ) * ((pref rowSum m : ℕ) : ℤ) := by
    exact_mod_cast hR
  rw [hRz]
  ring

/-- Second-order recurrence for the row sums. -/
lemma rowSum_step (k : ℕ) :
    ((rowSum (k + 3) : ℕ) : ℤ)
      = ((k : ℤ) + 4) * ((rowSum (k + 2) : ℕ) : ℤ)
        - ((k : ℤ) + 1) * ((rowSum (k + 1) : ℕ) : ℤ) := by
  have h3 := rowSum_eq (k + 3) (by omega)
  have h2 := rowSum_eq (k + 2) (by omega)
  have h1 := rowSum_eq (k + 1) (by omega)
  rw [show k + 3 - 1 = k + 2 from by omega] at h3
  rw [show k + 2 - 1 = k + 1 from by omega] at h2
  rw [show k + 1 - 1 = k from by omega] at h1
  have h3z : ((rowSum (k + 3) : ℕ) : ℤ)
      = 1 + ((k : ℤ) + 2) * ((pref rowSum (k + 2) : ℕ) : ℤ) := by exact_mod_cast h3
  have h2z : ((rowSum (k + 2) : ℕ) : ℤ)
      = 1 + ((k : ℤ) + 1) * ((pref rowSum (k + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  have h1z : ((rowSum (k + 1) : ℕ) : ℤ)
      = 1 + (k : ℤ) * ((pref rowSum k : ℕ) : ℤ) := by exact_mod_cast h1
  have e2 : ((pref rowSum (k + 2) : ℕ) : ℤ)
      = 1 + ((k : ℤ) + 2) * ((pref rowSum (k + 1) : ℕ) : ℤ) := by
    have h := pref_rowSum_step (k + 1)
    rw [show k + 1 + 1 = k + 2 from by omega] at h
    exact h
  have e1 : ((pref rowSum (k + 1) : ℕ) : ℤ)
      = 1 + ((k : ℤ) + 1) * ((pref rowSum k : ℕ) : ℤ) := pref_rowSum_step k
  rw [h3z, h2z, h1z, e2, e1]
  ring

/-- OEIS A002627 (offset 0), defined by its OEIS NAME:
`a(n) = n*a(n-1) + 1`, `a(0) = 0`. -/
def a002627 : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((n : ℤ) + 1) * a002627 n + 1

/-- OEIS A193657 (offset 0), defined by its OEIS NAME "First difference of
A002627": `a(n) = A002627(n+1) - A002627(n)`. -/
def a193657 (n : ℕ) : ℤ := a002627 (n + 1) - a002627 n

/-- The first difference of `A002627` is `n * A002627(n) + 1`. -/
lemma a193657_eq (n : ℕ) : a193657 n = (n : ℤ) * a002627 n + 1 := by
  cases n with
  | zero => simp [a193657, a002627]
  | succ n =>
      unfold a193657
      have h : a002627 (n + 1 + 1) = ((n : ℤ) + 2) * a002627 (n + 1) + 1 := rfl
      have h0 : a002627 (n + 1) = ((n : ℤ) + 1) * a002627 n + 1 := rfl
      rw [h, h0]
      push_cast
      ring

/-- The second-order recurrence recorded in OEIS A193657 for its sequence. -/
lemma a193657_rec (m : ℕ) :
    a193657 (m + 2) = ((m : ℤ) + 4) * a193657 (m + 1) - ((m : ℤ) + 1) * a193657 m := by
  rw [a193657_eq (m + 2), a193657_eq (m + 1), a193657_eq m]
  have h1 : a002627 (m + 1) = ((m : ℤ) + 1) * a002627 m + 1 := rfl
  have h2 : a002627 (m + 2) = ((m : ℤ) + 2) * a002627 (m + 1) + 1 := rfl
  rw [h2, h1]
  push_cast
  ring

/-- Conjecture (4): the row sums are `A193657`. -/
theorem row_sums : ∀ n, ((rowSum (n + 1) : ℕ) : ℤ) = a193657 n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have hstep := rowSum_step n
      have ih1 := row_sums (n + 1)
      have ih2 := row_sums n
      show ((rowSum (n + 3) : ℕ) : ℤ) = a193657 (n + 2)
      rw [hstep, ih1, ih2, a193657_rec n]

/-- Prefix sums for integer-valued functions. -/
def prefZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => prefZ f m + f (m + 1)

@[simp] lemma prefZ_zero (f : ℕ → ℤ) : prefZ f 0 = 0 := rfl

@[simp] lemma prefZ_succ (f : ℕ → ℤ) (m : ℕ) :
    prefZ f (m + 1) = prefZ f m + f (m + 1) := rfl

lemma prefZ_eq_sum (f : ℕ → ℤ) (m : ℕ) :
    prefZ f m = ∑ j ∈ range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prefZ_succ, ih, sum_range_succ]

/-- Alternating sums of the rows: `alt n = T(n,1) - T(n,2) + ...`. -/
def alt (n : ℕ) : ℤ := ∑ k ∈ range n, (-1 : ℤ) ^ k * (T n (k + 1) : ℤ)

/-- Above the diagonal the triangle vanishes, so the truncated alternating sum
equals `alt`. -/
lemma sum_range_alt {i m : ℕ} (him : i < m) :
    ∑ k ∈ range m, (-1 : ℤ) ^ k * (T (i + 1) (k + 1) : ℤ) = alt (i + 1) := by
  rw [show m = (i + 1) + (m - (i + 1)) from by omega, sum_range_add]
  have hzero :
      ∑ x ∈ range (m - (i + 1)), (-1 : ℤ) ^ (i + 1 + x) * (T (i + 1) (i + 1 + x + 1) : ℤ) = 0 := by
    refine sum_eq_zero ?_
    intro x _
    have hT : T (i + 1) (i + 1 + x + 1) = 0 :=
      col_eq_zero_of_lt (i + 1 + x + 1) (i + 1) (by omega)
    rw [hT]
    ring
  rw [hzero, add_zero]
  rfl

/-- The alternating sums satisfy `alt (m+2) = 1 - (m+1) (alt 1 + ... + alt (m+1))`. -/
lemma alt_step (m : ℕ) :
    alt (m + 2) = 1 - ((m : ℤ) + 1) * prefZ alt (m + 1) := by
  unfold alt
  rw [sum_range_succ']
  have h1 : (-1 : ℤ) ^ 0 * (T (m + 2) (0 + 1) : ℤ) = 1 := by
    have hT : T (m + 2) 1 = 1 := by
      show col 1 (m + 2) = 1
      exact col_one_succ (m + 1)
    rw [hT]
    norm_num
  rw [h1]
  have h2 : ∀ k, (-1 : ℤ) ^ (k + 1) * (T (m + 2) (k + 1 + 1) : ℤ)
      = -((m : ℤ) + 1) * ∑ i ∈ range (m + 1), ((-1 : ℤ) ^ k * (T (i + 1) (k + 1) : ℤ)) := by
    intro k
    have hcol := T_succ (m + 2) k
    rw [show m + 2 - 1 = m + 1 from by omega] at hcol
    have hp : (-1 : ℤ) ^ (k + 1) = -((-1) ^ k) := by
      rw [pow_succ]
      ring
    rw [hp, hcol]
    push_cast
    rw [← Finset.mul_sum]
    ring
  simp_rw [h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcongr : ∑ i ∈ range (m + 1), ∑ k ∈ range (m + 1),
        (-1 : ℤ) ^ k * (T (i + 1) (k + 1) : ℤ) = ∑ i ∈ range (m + 1), alt (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact sum_range_alt (by simpa using hi)
  rw [hcongr, prefZ_eq_sum]
  simp only [alt]
  ring

/-- The prefix sums of the alternating sums satisfy `Q(m+1) = 1 + (1-m) Q(m)`. -/
lemma prefZ_alt_step (m : ℕ) :
    prefZ alt (m + 1) = 1 + (1 - (m : ℤ)) * prefZ alt m := by
  rcases m with _ | m
  · rw [prefZ_succ, prefZ_zero, alt]
    simp [T, col_one_succ]
  · rw [prefZ_succ]
    have h := alt_step m
    have hQ : prefZ alt (m + 1) = prefZ alt (m + 1) := rfl
    rw [h]
    push_cast
    ring

/-- Second-order recurrence for the alternating sums. -/
lemma alt_step2 (k : ℕ) :
    alt (k + 5) = -((k : ℤ) + 2) * alt (k + 4) + ((k : ℤ) + 1) * alt (k + 3) := by
  have h5 := alt_step (k + 3)
  have h4 := alt_step (k + 2)
  have h3 := alt_step (k + 1)
  have e4 := prefZ_alt_step (k + 3)
  have e3 := prefZ_alt_step (k + 2)
  rw [h5, h4, h3, e4, e3]
  push_cast
  ring

/-- OEIS A000255 (offset 0), defined by the recurrence recorded there:
`a(0) = a(1) = 1` and `a(n) = n a(n-1) + (n-1) a(n-2)` for `n >= 2`. -/
def a000255 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => ((n : ℤ) + 2) * a000255 (n + 1) + ((n : ℤ) + 1) * a000255 n

/-- The alternating sums are `(-1)^n A000255(n-3)`. -/
theorem alt_formula : ∀ n, alt (n + 3) = (-1 : ℤ) ^ (n + 3) * a000255 n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
      have hstep := alt_step2 (n + 1)
      have ih1 := alt_formula (n + 2)
      have ih2 := alt_formula (n + 1)
      show alt (n + 6) = (-1 : ℤ) ^ (n + 6) * a000255 (n + 3)
      rw [hstep, ih1, ih2]
      have s1 : (-1 : ℤ) ^ (n + 5) = -((-1) ^ (n + 4)) := by
        rw [show n + 5 = (n + 4) + 1 from by omega, pow_succ]
        ring
      have s2 : (-1 : ℤ) ^ (n + 6) = (-1) ^ (n + 4) := by
        rw [show n + 6 = (n + 4) + 2 from by omega, pow_add]
        norm_num
      have ha : a000255 (n + 3)
          = ((n : ℤ) + 3) * a000255 (n + 2) + ((n : ℤ) + 2) * a000255 (n + 1) := rfl
      rw [s1, s2, ha]
      push_cast
      ring

/-- Conjecture (5): the alternating sum is `A000255`. -/
theorem alternating_sum (n : ℕ) :
    a000255 n
      = ∑ j ∈ range (n + 3), (-1 : ℤ) ^ (n + (j + 1)) * (T (n + 3) (j + 1) : ℤ) := by
  have hform := alt_formula n
  have hterm : ∀ j, (-1 : ℤ) ^ (n + (j + 1)) * (T (n + 3) (j + 1) : ℤ)
      = (-1) ^ n * ((-1) ^ (j + 1) * (T (n + 3) (j + 1) : ℤ)) := by
    intro j
    rw [pow_add]
    ring
  have hneg : ∑ j ∈ range (n + 3), (-1 : ℤ) ^ (j + 1) * (T (n + 3) (j + 1) : ℤ)
      = -alt (n + 3) := by
    unfold alt
    calc ∑ j ∈ range (n + 3), (-1 : ℤ) ^ (j + 1) * (T (n + 3) (j + 1) : ℤ)
        = ∑ j ∈ range (n + 3), -((-1 : ℤ) ^ j * (T (n + 3) (j + 1) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_succ]
            ring
      _ = -∑ j ∈ range (n + 3), (-1 : ℤ) ^ j * (T (n + 3) (j + 1) : ℤ) := by
            rw [Finset.sum_neg_distrib]
  simp_rw [hterm]
  rw [← Finset.mul_sum, hneg, hform]
  have hs : (-1 : ℤ) ^ n * (-1) ^ (n + 3) = -1 := by
    rw [← pow_add]
    have hn : n + (n + 3) = 2 * n + 3 := by ring
    rw [hn, show 2 * n + 3 = 2 * n + 3 from rfl, pow_add, pow_mul]
    norm_num
  have key : (-1 : ℤ) ^ n * (-((-1) ^ (n + 3) * a000255 n)) = a000255 n := by
    calc (-1 : ℤ) ^ n * (-((-1) ^ (n + 3) * a000255 n))
        = -(((-1) ^ n * (-1) ^ (n + 3)) * a000255 n) := by ring
      _ = -((-1) * a000255 n) := by rw [hs]
      _ = a000255 n := by ring
  exact key.symm

end ConjectureLab.OeisA398180
