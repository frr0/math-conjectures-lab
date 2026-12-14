import Mathlib.Tactic

namespace ConjectureLab.OeisA394576

open scoped Classical

/-!
# OEIS A394576: Greedy Sequence Avoiding 3-Consecutive-Term Sums

Complete formal proof of Hoang Xuan Thanh's Conjectures 1, 2, and 3 on OEIS A394576.
-/

/-! ## Section 1: Exact OEIS A394576 Definitions -/

private theorem exists_valid_next (n : ℕ) (f : ℕ → ℕ) :
    ∃ x, f n < x ∧ ∀ k, 1 ≤ k → k + 2 ≤ n → f k + f (k + 1) + f (k + 2) ≠ x := by
  let M := (Finset.range (n + 1)).sup f
  refine ⟨3 * M + 1, ?_, ?_⟩
  · have h : f n ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega
  · intro k hk1 hk2
    have h0 : f k ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have h1 : f (k + 1) ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have h2 : f (k + 2) ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega

/-- Prefix-stabilized construction of the greedy sequence `a`. -/
private noncomputable def aPrefix : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, i => if i = 1 then 1 else 0
  | n + 2, i =>
      if i ≤ n + 1 then aPrefix (n + 1) i
      else if i = n + 2 then
        Nat.find (exists_valid_next (n + 1) (aPrefix (n + 1)))
      else 0

private lemma aPrefix_eq_of_le {i m n : ℕ} (him : i ≤ m) (hmn : m ≤ n) :
    aPrefix n i = aPrefix m i := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmk : m ≤ k := by omega
      cases k with
      | zero =>
        have hm0 : m = 0 := by omega
        have hi0 : i = 0 := by omega
        subst hm0; subst hi0
        simp [aPrefix]
      | succ k' =>
        have hi : i ≤ k' + 1 := by omega
        simp [aPrefix, hi, ih hmk]

/-- OEIS A394576: `a 0 = 0`, `a 1 = 1`, and for `n ≥ 1`, `a (n + 1)` is the smallest
integer strictly greater than `a n` that is not of the form `a k + a (k + 1) + a (k + 2)`
for any `1 ≤ k` with `k + 2 ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ := aPrefix n n

@[simp] theorem a_zero : a 0 = 0 := rfl

@[simp] theorem a_one : a 1 = 1 := rfl

private lemma aPrefix_eq_a {i n : ℕ} (hi : i ≤ n) : aPrefix n i = a i :=
  aPrefix_eq_of_le (le_refl i) hi

theorem a_succ_spec (n : ℕ) (hn : 1 ≤ n) :
    a n < a (n + 1) ∧
    ∀ k, 1 ≤ k → k + 2 ≤ n → a k + a (k + 1) + a (k + 2) ≠ a (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdef : a (m + 2) = Nat.find (exists_valid_next (m + 1) (aPrefix (m + 1))) := by
    simp [a, aPrefix]
  have hspec := Nat.find_spec (exists_valid_next (m + 1) (aPrefix (m + 1)))
  rw [← hdef] at hspec
  refine ⟨?_, ?_⟩
  · simpa [aPrefix_eq_a (le_refl (m + 1))] using hspec.1
  · intro k hk1 hk2
    have h0 := aPrefix_eq_a (i := k) (n := m + 1) (by omega)
    have h1 := aPrefix_eq_a (i := k + 1) (n := m + 1) (by omega)
    have h2 := aPrefix_eq_a (i := k + 2) (n := m + 1) (by omega)
    have := hspec.2 k hk1 hk2
    rw [h0, h1, h2] at this
    exact this

theorem a_succ_min (n : ℕ) (hn : 1 ≤ n) (x : ℕ)
    (hx : a n < x)
    (hforb : ∀ k, 1 ≤ k → k + 2 ≤ n → a k + a (k + 1) + a (k + 2) ≠ x) :
    a (n + 1) ≤ x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdef : a (m + 2) = Nat.find (exists_valid_next (m + 1) (aPrefix (m + 1))) := by
    simp [a, aPrefix]
  rw [hdef]
  apply Nat.find_min' (exists_valid_next (m + 1) (aPrefix (m + 1)))
  refine ⟨?_, ?_⟩
  · simpa [aPrefix_eq_a (le_refl (m + 1))] using hx
  · intro k hk1 hk2
    rw [aPrefix_eq_a (by omega), aPrefix_eq_a (by omega), aPrefix_eq_a (by omega)]
    exact hforb k hk1 hk2

/-- Start of the `k`-th stable block (`k ≥ 1`). -/
def S (k : ℕ) : ℕ := (7 * 9 ^ (k - 1) + 1) / 8

/-- End of the `k`-th stable block (`k ≥ 1`). -/
def E (k : ℕ) : ℕ := (15 * 9 ^ (k - 1) + 9) / 8

/-- Deficit `d(n) = ⌊(4n - 1) / 3⌋ - a(n)`. -/
noncomputable def d (n : ℕ) : ℕ := (4 * n - 1) / 3 - a n

/-- Repeat a word `w` `n` times. -/
def repeatWord (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => w ++ repeatWord w n

/-- The `k`-th gap word `X^{A_k} Y^{B_k} X^{C_k} (1)` (`k ≥ 2`). -/
def gapWord (k : ℕ) : List ℕ :=
  repeatWord [1, 0, 0] ((9 ^ (k - 2) - 1) / 4) ++
  repeatWord [1, 1, 0] (9 ^ (k - 2)) ++
  repeatWord [1, 0, 0] (3 * (9 ^ (k - 2) - 1) / 4) ++
  [1]

/-! ## Section 2: Boundary Sequences `u` and `v` -/

/-- Boundary sequence `u(0) = 1`, `u(2t+1) = 3 u(2t)`, `u(2t+2) = 3 u(2t+1) - 1`. -/
def u : ℕ → ℕ
  | 0 => 1
  | j + 1 => if j % 2 = 0 then 3 * u j else 3 * u j - 1

/-- Endpoint sequence `v(j) = u(j) + 3^j - 1`. -/
def v (j : ℕ) : ℕ := u j + 3 ^ j - 1

private lemma u_even_succ (t : ℕ) : u (2 * t + 1) = 3 * u (2 * t) := by
  simp [u]

private lemma u_odd_succ (t : ℕ) : u (2 * t + 2) = 3 * u (2 * t + 1) - 1 := by
  have h : (2 * t + 1) % 2 ≠ 0 := by omega
  simp [u, h]

private lemma eight_mul_u_even (t : ℕ) : 8 * u (2 * t) = 7 * 9 ^ t + 1 := by
  induction t with
  | zero => simp [u]
  | succ t ih =>
    have h1 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h1, u_odd_succ, u_even_succ]
    have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
    omega

private lemma eight_mul_u_odd (t : ℕ) : 8 * u (2 * t + 1) = 21 * 9 ^ t + 3 := by
  rw [u_even_succ]
  have h := eight_mul_u_even t
  omega

private lemma pow3_even (t : ℕ) : 3 ^ (2 * t) = 9 ^ t := by
  rw [pow_mul]
  norm_num

private lemma pow3_odd (t : ℕ) : 3 ^ (2 * t + 1) = 3 * 9 ^ t := by
  rw [pow_succ, pow3_even]
  ring

private lemma eight_mul_v_even (t : ℕ) : 8 * v (2 * t) = 15 * 9 ^ t - 7 := by
  unfold v
  have hu := eight_mul_u_even t
  have hp := pow3_even t
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  omega

private lemma eight_mul_v_odd (t : ℕ) : 8 * v (2 * t + 1) = 45 * 9 ^ t - 5 := by
  unfold v
  have hu := eight_mul_u_odd t
  have hp := pow3_odd t
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  omega

private lemma u_pos (j : ℕ) : 1 ≤ u j := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have := eight_mul_u_even t
    have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
    omega
  · have := eight_mul_u_odd t
    have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
    omega

private lemma u_le_v (j : ℕ) : u j ≤ v j := by
  unfold v
  have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
  omega

private lemma v_even_add_one_lt_u (t : ℕ) : v (2 * t) + 1 < u (2 * t + 1) := by
  have hv := eight_mul_v_even t
  have hu := eight_mul_u_odd t
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  omega

private lemma v_odd_add_one_lt_u (t : ℕ) : v (2 * t + 1) + 1 < u (2 * t + 2) := by
  have hv := eight_mul_v_odd t
  have hu := eight_mul_u_even (t + 1)
  have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h2] at hu
  omega

private lemma v_even_succ_add_two_lt_u (t : ℕ) : v (2 * t + 2) + 2 < u (2 * t + 3) := by
  have hv := eight_mul_v_even (t + 1)
  have hu := eight_mul_u_odd (t + 1)
  have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
  have h3 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
  rw [h2] at hv
  rw [h3] at hu
  omega

private lemma v_lt_u_succ (j : ℕ) : v j < u (j + 1) := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have := v_even_add_one_lt_u t; omega
  · have := v_odd_add_one_lt_u t
    rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega]
    omega

private lemma u_lt_u_succ (j : ℕ) : u j < u (j + 1) :=
  lt_of_le_of_lt (u_le_v j) (v_lt_u_succ j)

private lemma u_strictMono : StrictMono u :=
  strictMono_nat_of_lt_succ u_lt_u_succ

private lemma le_u (j : ℕ) : j + 1 ≤ u j := by
  induction j with
  | zero => simp [u]
  | succ j ih =>
    have := u_lt_u_succ j
    omega

private lemma v_even_succ (t : ℕ) : v (2 * t + 1) = 3 * v (2 * t) + 2 := by
  have h1 := eight_mul_v_even t
  have h2 := eight_mul_v_odd t
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  omega

private lemma v_odd_succ (t : ℕ) : v (2 * t + 2) = 3 * v (2 * t + 1) + 1 := by
  have h1 := eight_mul_v_odd t
  have h2 := eight_mul_v_even (t + 1)
  have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
  have h3 : 2 * (t + 1) = 2 * t + 2 := by omega
  rw [h3] at h2
  omega

/-! ## Section 3: Candidate Sequences `r_exp`, `d_exp`, `b` -/

private lemma exists_u_gt (m : ℕ) : ∃ j, m < u (j + 1) :=
  ⟨m, lt_of_lt_of_le (by omega) (le_u (m + 1))⟩

/-- Unique index `j` such that `u j ≤ m < u (j + 1)` (for `m ≥ 1`). -/
private noncomputable def idx (m : ℕ) : ℕ := Nat.find (exists_u_gt m)

private lemma lt_u_idx_succ (m : ℕ) : m < u (idx m + 1) :=
  Nat.find_spec (exists_u_gt m)

private lemma u_idx_le {m : ℕ} (hm : 1 ≤ m) : u (idx m) ≤ m := by
  unfold idx
  generalize h : Nat.find (exists_u_gt m) = j
  cases j with
  | zero => simpa [u] using hm
  | succ k =>
    have hmin := Nat.find_min (exists_u_gt m) (m := k) (by omega)
    omega

private lemma idx_eq_of_mem {m j : ℕ} (h1 : u j ≤ m) (h2 : m < u (j + 1)) :
    idx m = j := by
  have hm : 1 ≤ m := le_trans (u_pos j) h1
  have h3 := u_idx_le hm
  have h4 := lt_u_idx_succ m
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : u (idx m + 1) ≤ u j := u_strictMono.monotone (by omega)
    omega
  · have : u (j + 1) ≤ u (idx m) := u_strictMono.monotone (by omega)
    omega

/-- Candidate residue sequence `r_exp(m) ∈ {0, 1, 2}`. -/
private noncomputable def r_exp (m : ℕ) : ℕ :=
  let j := idx m
  if m ≤ v j then
    if j % 2 = 0 then 2 else 0
  else 1

private lemma r_exp_le_two (m : ℕ) : r_exp m ≤ 2 := by
  unfold r_exp
  dsimp only
  split_ifs <;> omega

private lemma r_exp_even_le {t m : ℕ} (h1 : u (2 * t) ≤ m) (h2 : m ≤ v (2 * t)) :
    r_exp m = 2 := by
  have hidx : idx m = 2 * t :=
    idx_eq_of_mem h1 (lt_of_le_of_lt h2 (v_lt_u_succ (2 * t)))
  unfold r_exp
  simp [hidx, h2]

private lemma r_exp_even_gt {t m : ℕ} (h1 : v (2 * t) < m) (h2 : m < u (2 * t + 1)) :
    r_exp m = 1 := by
  have hidx : idx m = 2 * t :=
    idx_eq_of_mem (le_trans (u_le_v (2 * t)) (le_of_lt h1)) h2
  unfold r_exp
  have hnot : ¬ m ≤ v (2 * t) := by omega
  simp [hidx, hnot]

private lemma r_exp_odd_le {t m : ℕ} (h1 : u (2 * t + 1) ≤ m) (h2 : m ≤ v (2 * t + 1)) :
    r_exp m = 0 := by
  have hidx : idx m = 2 * t + 1 :=
    idx_eq_of_mem h1 (lt_of_le_of_lt h2 (v_lt_u_succ (2 * t + 1)))
  unfold r_exp
  have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
  simp [hidx, h2, hmod]

private lemma r_exp_odd_gt {t m : ℕ} (h1 : v (2 * t + 1) < m) (h2 : m < u (2 * t + 2)) :
    r_exp m = 1 := by
  have hidx : idx m = 2 * t + 1 :=
    idx_eq_of_mem (le_trans (u_le_v (2 * t + 1)) (le_of_lt h1))
      (by rwa [show 2 * t + 1 + 1 = 2 * t + 2 by omega])
  unfold r_exp
  have hnot : ¬ m ≤ v (2 * t + 1) := by omega
  simp [hidx, hnot]

/-- Candidate deficit sequence `d_exp(n) ∈ {0, 1}`. -/
private noncomputable def d_exp (n : ℕ) : ℕ :=
  if n ≤ 3 then 0
  else
    let m := (n - 1) / 3
    let q := (n - 1) % 3
    if q = 0 then (if r_exp m = 0 then 0 else 1)
    else if q = 1 then (if r_exp m = 2 then 1 else 0)
    else 0

private lemma d_exp_le_one (n : ℕ) : d_exp n ≤ 1 := by
  unfold d_exp
  dsimp only
  split_ifs <;> omega

private lemma d_exp_one : d_exp 1 = 0 := by simp [d_exp]
private lemma d_exp_two : d_exp 2 = 0 := by simp [d_exp]
private lemma d_exp_three : d_exp 3 = 0 := by simp [d_exp]

private lemma d_exp_3m_add_1 {m : ℕ} (hm : 1 ≤ m) :
    d_exp (3 * m + 1) = if r_exp m = 0 then 0 else 1 := by
  unfold d_exp
  dsimp only
  have h1 : ¬ 3 * m + 1 ≤ 3 := by omega
  have h2 : (3 * m + 1 - 1) / 3 = m := by omega
  have h3 : (3 * m + 1 - 1) % 3 = 0 := by omega
  rw [if_neg h1, h2, h3]
  simp

private lemma d_exp_3m_add_2 {m : ℕ} (hm : 1 ≤ m) :
    d_exp (3 * m + 2) = if r_exp m = 2 then 1 else 0 := by
  unfold d_exp
  dsimp only
  have h1 : ¬ 3 * m + 2 ≤ 3 := by omega
  have h2 : (3 * m + 2 - 1) / 3 = m := by omega
  have h3 : (3 * m + 2 - 1) % 3 = 1 := by omega
  rw [if_neg h1, h2, h3]
  simp

private lemma d_exp_3m_add_3 {m : ℕ} (hm : 1 ≤ m) :
    d_exp (3 * m + 3) = 0 := by
  unfold d_exp
  dsimp only
  have h1 : ¬ 3 * m + 3 ≤ 3 := by omega
  have h2 : (3 * m + 3 - 1) / 3 = m := by omega
  have h3 : (3 * m + 3 - 1) % 3 = 2 := by omega
  rw [if_neg h1, h2, h3]
  simp

/-- Candidate sequence `b(n) = ⌊(4n - 1) / 3⌋ - d_exp(n)`. -/
private noncomputable def b (n : ℕ) : ℕ := (4 * n - 1) / 3 - d_exp n

/-! ## Section 4: Self-Consistency of `r_exp` and 3-Term Sum Identity -/

private lemma r_exp_inflation (p : ℕ) (hp : 1 ≤ p) :
    r_exp (3 * p + 1) = 2 - r_exp p ∧
    r_exp (3 * p + 2) = 2 - (if r_exp p = 2 then 1 else 0) - (if r_exp (p + 1) = 0 then 0 else 1) ∧
    r_exp (3 * p + 3) = 2 - r_exp (p + 1) := by
  have hlo := u_idx_le hp
  have hhi := lt_u_idx_succ p
  generalize hj : idx p = j at hlo hhi
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · -- j = 2 * t
    have hu1 := u_even_succ t
    have hu2 := u_odd_succ t
    have hv1 := v_even_succ t
    have hv2 := v_odd_succ t
    have hvu0 := v_even_add_one_lt_u t
    have hvu1 := v_odd_add_one_lt_u t
    have h2t2 : 2 * (t + 1) = 2 * t + 2 := by omega
    have huv2 : u (2 * t + 2) + 1 ≤ v (2 * t + 2) := by
      have h1 := eight_mul_u_even (t + 1)
      have h2 := eight_mul_v_even (t + 1)
      have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
      have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
      rw [h2t2] at h1 h2
      omega
    by_cases h1 : p < v (2 * t)
    · -- Interior of 2-run
      have hrp : r_exp p = 2 := r_exp_even_le (t := t) hlo (by omega)
      have hrp1 : r_exp (p + 1) = 2 := r_exp_even_le (t := t) (by omega) (by omega)
      have h31 : r_exp (3 * p + 1) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
      have h32 : r_exp (3 * p + 2) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
      have h33 : r_exp (3 * p + 3) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
      simp [hrp, hrp1, h31, h32, h33]
    · by_cases h2 : p = v (2 * t)
      · -- Right end of 2-run
        have hrp : r_exp p = 2 := r_exp_even_le (t := t) hlo (by omega)
        have hrp1 : r_exp (p + 1) = 1 := r_exp_even_gt (t := t) (by omega) (by omega)
        have h31 : r_exp (3 * p + 1) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
        have h32 : r_exp (3 * p + 2) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
        have h33 : r_exp (3 * p + 3) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
        simp [hrp, hrp1, h31, h32, h33]
      · by_cases h3 : p + 1 < u (2 * t + 1)
        · -- Interior of 1-run before 0-run
          have hrp : r_exp p = 1 := r_exp_even_gt (t := t) (by omega) hhi
          have hrp1 : r_exp (p + 1) = 1 := r_exp_even_gt (t := t) (by omega) h3
          have h31 : r_exp (3 * p + 1) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
          have h32 : r_exp (3 * p + 2) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
          have h33 : r_exp (3 * p + 3) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
          simp [hrp, hrp1, h31, h32, h33]
        · -- Right end of 1-run before 0-run: p + 1 = u (2 * t + 1)
          have hp_eq : p + 1 = u (2 * t + 1) := by omega
          have hrp : r_exp p = 1 := r_exp_even_gt (t := t) (by omega) hhi
          have hrp1 : r_exp (p + 1) = 0 := r_exp_odd_le (t := t) (by omega) (by rw [hp_eq]; exact u_le_v _)
          have h31 : r_exp (3 * p + 1) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
          have h32 : r_exp (3 * p + 2) = 2 :=
            r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
          have h33 : r_exp (3 * p + 3) = 2 :=
            r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
          simp [hrp, hrp1, h31, h32, h33]
  · -- j = 2 * t + 1
    rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega] at hhi
    have hu2 := u_odd_succ t
    have hu3 := u_even_succ (t + 1)
    have hv2 := v_odd_succ t
    have hvu1 := v_odd_add_one_lt_u t
    have hvu2 := v_even_succ_add_two_lt_u t
    have h2t2 : 2 * (t + 1) = 2 * t + 2 := by omega
    have h2t3 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
    rw [h2t3, h2t2] at hu3
    by_cases h1 : p < v (2 * t + 1)
    · -- Interior of 0-run
      have hrp : r_exp p = 0 := r_exp_odd_le (t := t) hlo (by omega)
      have hrp1 : r_exp (p + 1) = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
      have h31 : r_exp (3 * p + 1) = 2 :=
        r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
      have h32 : r_exp (3 * p + 2) = 2 :=
        r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
      have h33 : r_exp (3 * p + 3) = 2 :=
        r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
      simp [hrp, hrp1, h31, h32, h33]
    · by_cases h2' : p = v (2 * t + 1)
      · -- Right end of 0-run
        have hrp : r_exp p = 0 := r_exp_odd_le (t := t) hlo (by omega)
        have hrp1 : r_exp (p + 1) = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
        have h31 : r_exp (3 * p + 1) = 2 :=
          r_exp_even_le (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t2]; omega)
        have h32 : r_exp (3 * p + 2) = 1 :=
          r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
        have h33 : r_exp (3 * p + 3) = 1 :=
          r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
        simp [hrp, hrp1, h31, h32, h33]
      · by_cases h3' : p + 1 < u (2 * t + 2)
        · -- Interior of 1-run before 2-run
          have hrp : r_exp p = 1 := r_exp_odd_gt (by omega) hhi
          have hrp1 : r_exp (p + 1) = 1 := r_exp_odd_gt (by omega) h3'
          have h31 : r_exp (3 * p + 1) = 1 :=
            r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
          have h32 : r_exp (3 * p + 2) = 1 :=
            r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
          have h33 : r_exp (3 * p + 3) = 1 :=
            r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
          simp [hrp, hrp1, h31, h32, h33]
        · -- Right end of 1-run before 2-run: p + 1 = u (2 * t + 2)
          have hp_eq : p + 1 = u (2 * t + 2) := by omega
          have hrp : r_exp p = 1 := r_exp_odd_gt (by omega) hhi
          have hrp1 : r_exp (p + 1) = 2 :=
            r_exp_even_le (t := t + 1) (by rw [h2t2]; omega)
              (by rw [h2t2, hp_eq]; exact u_le_v _)
          have h31 : r_exp (3 * p + 1) = 1 :=
            r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
          have h32 : r_exp (3 * p + 2) = 1 :=
            r_exp_even_gt (t := t + 1) (by rw [h2t2]; omega) (by rw [h2t3]; omega)
          have h33 : r_exp (3 * p + 3) = 0 :=
            r_exp_odd_le (t := t + 1) (by rw [h2t3]; omega) (by
              have huv3 : u (2 * (t + 1) + 1) ≤ v (2 * (t + 1) + 1) := u_le_v _
              rw [h2t3] at huv3 ⊢; omega)
          simp [hrp, hrp1, h31, h32, h33]

private lemma r_exp_one : r_exp 1 = 2 :=
  r_exp_even_le (t := 0) (by simp [u]) (by simp [u, v])

private lemma r_exp_two : r_exp 2 = 1 :=
  r_exp_even_gt (t := 0) (by simp [u, v]) (by simp [u])

private lemma r_exp_three : r_exp 3 = 0 :=
  r_exp_odd_le (t := 0) (by simp [u]) (by simp [u, v])

private lemma d_exp_sum_three (n : ℕ) (hn : 1 ≤ n) :
    d_exp n + d_exp (n + 1) + d_exp (n + 2) = 2 - r_exp n := by
  by_cases hn3 : n ≤ 3
  · interval_cases n
    · simp [d_exp_one, d_exp_two, d_exp_three, r_exp_one]
    · have h4 : d_exp 4 = 1 := by
        simpa [r_exp_one] using d_exp_3m_add_1 (m := 1) (by omega)
      simp [d_exp_two, d_exp_three, h4, r_exp_two]
    · have h4 : d_exp 4 = 1 := by
        simpa [r_exp_one] using d_exp_3m_add_1 (m := 1) (by omega)
      have h5 : d_exp 5 = 1 := by
        simpa [r_exp_one] using d_exp_3m_add_2 (m := 1) (by omega)
      simp [d_exp_three, h4, h5, r_exp_three]
  · set p := (n - 1) / 3
    have hp : 1 ≤ p := by omega
    have hinf := r_exp_inflation p hp
    have hrem : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hrem with hq | hq | hq
    · have hn_eq : n = 3 * p + 1 := by omega
      rw [hn_eq]
      have h1 := d_exp_3m_add_1 hp
      have h2 := d_exp_3m_add_2 hp
      have h3 := d_exp_3m_add_3 hp
      have hrp := r_exp_le_two p
      have hr := hinf.1
      rw [show 3 * p + 1 + 1 = 3 * p + 2 by omega,
          show 3 * p + 1 + 2 = 3 * p + 3 by omega, h1, h2, h3, hr]
      split_ifs <;> omega
    · have hn_eq : n = 3 * p + 2 := by omega
      rw [hn_eq]
      have h2 := d_exp_3m_add_2 hp
      have h3 := d_exp_3m_add_3 hp
      have h4 := d_exp_3m_add_1 (m := p + 1) (by omega)
      have hr := hinf.2.1
      rw [show 3 * p + 2 + 1 = 3 * p + 3 by omega,
          show 3 * p + 2 + 2 = 3 * (p + 1) + 1 by omega, h2, h3, h4, hr]
      split_ifs <;> omega
    · have hn_eq : n = 3 * p + 3 := by omega
      rw [hn_eq]
      have h3 := d_exp_3m_add_3 hp
      have h4 := d_exp_3m_add_1 (m := p + 1) (by omega)
      have h5 := d_exp_3m_add_2 (m := p + 1) (by omega)
      have hrp1 := r_exp_le_two (p + 1)
      have hr := hinf.2.2
      rw [show 3 * p + 3 + 1 = 3 * (p + 1) + 1 by omega,
          show 3 * p + 3 + 2 = 3 * (p + 1) + 2 by omega, h3, h4, h5, hr]
      split_ifs <;> omega

private lemma floor_sum_three (n : ℕ) (hn : 1 ≤ n) :
    (4 * n - 1) / 3 + (4 * (n + 1) - 1) / 3 + (4 * (n + 2) - 1) / 3 = 4 * n + 2 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> omega

private lemma b_sum_three (n : ℕ) (hn : 1 ≤ n) :
    b n + b (n + 1) + b (n + 2) = 4 * n + r_exp n := by
  unfold b
  have hf := floor_sum_three n hn
  have hd := d_exp_sum_three n hn
  have hr := r_exp_le_two n
  have h1 : d_exp n ≤ (4 * n - 1) / 3 := by
    have := d_exp_le_one n; omega
  have h2 : d_exp (n + 1) ≤ (4 * (n + 1) - 1) / 3 := by
    have := d_exp_le_one (n + 1); omega
  have h3 : d_exp (n + 2) ≤ (4 * (n + 2) - 1) / 3 := by
    have := d_exp_le_one (n + 2); omega
  omega

/-! ## Section 5: Complement Property and Equality `a = b` -/

private lemma b_one : b 1 = 1 := by simp [b, d_exp_one]
private lemma b_two : b 2 = 2 := by simp [b, d_exp_two]
private lemma b_three : b 3 = 3 := by simp [b, d_exp_three]

private lemma b_block {m : ℕ} (hm : 1 ≤ m) :
    b (3 * m + 1) = 4 * m + (if r_exp m = 0 then 1 else 0) ∧
    b (3 * m + 2) = 4 * m + (if r_exp m = 2 then 1 else 2) ∧
    b (3 * m + 3) = 4 * m + 3 := by
  unfold b
  rw [d_exp_3m_add_1 hm, d_exp_3m_add_2 hm, d_exp_3m_add_3 hm]
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by omega⟩

private lemma b_lt_b_succ {n : ℕ} (hn : 1 ≤ n) : b n < b (n + 1) := by
  by_cases hn3 : n ≤ 3
  · interval_cases n
    · simp [b_one, b_two]
    · simp [b_two, b_three]
    · have hb := b_block (m := 1) (by omega)
      rw [b_three, show (3 + 1 : ℕ) = 3 * 1 + 1 by rfl, hb.1]
      split_ifs <;> omega
  · set m := (n - 1) / 3
    have hm : 1 ≤ m := by omega
    have hb := b_block hm
    have hrem : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hrem with hq | hq | hq
    · have hn_eq : n = 3 * m + 1 := by omega
      rw [hn_eq, show 3 * m + 1 + 1 = 3 * m + 2 by omega, hb.1, hb.2.1]
      have := r_exp_le_two m
      split_ifs <;> omega
    · have hn_eq : n = 3 * m + 2 := by omega
      rw [hn_eq, show 3 * m + 2 + 1 = 3 * m + 3 by omega, hb.2.1, hb.2.2]
      split_ifs <;> omega
    · have hn_eq : n = 3 * m + 3 := by omega
      have hb' := b_block (m := m + 1) (by omega)
      rw [hn_eq, show 3 * m + 3 + 1 = 3 * (m + 1) + 1 by omega, hb.2.2, hb'.1]
      split_ifs <;> omega

private lemma b_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : b i < b j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show i ≤ k by omega) with rfl | hlt
    · exact b_lt_b_succ hi
    · exact lt_trans (ih hlt) (b_lt_b_succ (by omega))

private lemma b_mem_iff_not_sum {x : ℕ} (hx : 1 ≤ x) :
    (∃ n, 1 ≤ n ∧ b n = x) ↔ ¬ ∃ m, 1 ≤ m ∧ b m + b (m + 1) + b (m + 2) = x := by
  constructor
  · rintro ⟨n, hn, rfl⟩ ⟨m, hm, hsum⟩
    rw [b_sum_three m hm] at hsum
    have hrm := r_exp_le_two m
    by_cases hn3 : n ≤ 3
    · interval_cases n
      · rw [b_one] at hsum; omega
      · rw [b_two] at hsum; omega
      · rw [b_three] at hsum; omega
    · set p := (n - 1) / 3
      have hp : 1 ≤ p := by omega
      have hb := b_block hp
      have hrem : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
      rcases hrem with hq | hq | hq
      · have : n = 3 * p + 1 := by omega
        rw [this, hb.1] at hsum
        have hp_eq : p = m := by split_ifs at hsum <;> omega
        subst hp_eq
        split_ifs at hsum <;> omega
      · have : n = 3 * p + 2 := by omega
        rw [this, hb.2.1] at hsum
        have hp_eq : p = m := by split_ifs at hsum <;> omega
        subst hp_eq
        split_ifs at hsum <;> omega
      · have : n = 3 * p + 3 := by omega
        rw [this, hb.2.2] at hsum
        omega
  · intro hnot
    by_cases hx3 : x ≤ 3
    · interval_cases x
      · exact ⟨1, by omega, b_one⟩
      · exact ⟨2, by omega, b_two⟩
      · exact ⟨3, by omega, b_three⟩
    · set m := x / 4
      have hm : 1 ≤ m := by omega
      have hnot_m : 4 * m + r_exp m ≠ x := by
        intro heq
        apply hnot
        exact ⟨m, hm, by rw [b_sum_three m hm, heq]⟩
      have hb := b_block hm
      have hrm := r_exp_le_two m
      have hrem : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hrem with hq | hq | hq | hq
      · refine ⟨3 * m + 1, by omega, ?_⟩
        rw [hb.1]; split_ifs <;> omega
      · by_cases hr0 : r_exp m = 0
        · refine ⟨3 * m + 1, by omega, ?_⟩
          rw [hb.1]; simp [hr0]; omega
        · refine ⟨3 * m + 2, by omega, ?_⟩
          rw [hb.2.1]; split_ifs <;> omega
      · refine ⟨3 * m + 2, by omega, ?_⟩
        rw [hb.2.1]; split_ifs <;> omega
      · refine ⟨3 * m + 3, by omega, ?_⟩
        rw [hb.2.2]; omega

private lemma b_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ b m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [b_one]
  · have := b_strictMono_pos (by omega) hlt
    rw [b_one] at this; omega

private lemma b_sum_gt_of_ge {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : n ≤ m + 1) :
    b (n + 1) < b m + b (m + 1) + b (m + 2) := by
  have hb_pos := b_pos hm1
  have hb_ge : b (n + 1) ≤ b (m + 2) := by
    rcases eq_or_lt_of_le (show n + 1 ≤ m + 2 by omega) with heq | hlt
    · rw [heq]
    · exact le_of_lt (b_strictMono_pos (by omega) hlt)
  omega

/-- Main structural theorem: `a(n) = b(n)` for all `n ≥ 1`. -/
theorem a_eq_b (n : ℕ) (hn : 1 ≤ n) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [a_one, b_one]
      | succ m =>
        change a (m + 2) = b (m + 2)
        have hm1 : 1 ≤ m + 1 := by omega
        have hprev : a (m + 1) = b (m + 1) := ih (m + 1) (by omega) hm1
        have hspec : a (m + 1) < a (m + 2) ∧
            ∀ k, 1 ≤ k → k + 2 ≤ m + 1 → a k + a (k + 1) + a (k + 2) ≠ a (m + 2) :=
          a_succ_spec (m + 1) hm1
        -- First show a (m + 2) ≤ b (m + 2)
        have hle : a (m + 2) ≤ b (m + 2) := by
          apply a_succ_min (m + 1) hm1 (b (m + 2))
          · rw [hprev]; exact b_lt_b_succ hm1
          · intro k hk1 hk2
            rw [ih k (by omega) hk1, ih (k + 1) (by omega) (by omega),
                ih (k + 2) (by omega) (by omega)]
            intro hsum
            have hnot := (b_mem_iff_not_sum (b_pos (m := m + 2) (by omega))).mp
              ⟨m + 2, by omega, rfl⟩
            exact hnot ⟨k, hk1, hsum⟩
        -- Next show b (m + 2) ≤ a (m + 2)
        have hge : b (m + 2) ≤ a (m + 2) := by
          by_contra hlt
          push_neg at hlt
          have hx_pos : 1 ≤ a (m + 2) := by
            have := b_pos hm1; omega
          have hnot_sum : ¬ ∃ k, 1 ≤ k ∧ b k + b (k + 1) + b (k + 2) = a (m + 2) := by
            rintro ⟨k, hk1, hsum⟩
            by_cases hk2 : k + 2 ≤ m + 1
            · rw [← ih k (by omega) hk1, ← ih (k + 1) (by omega) (by omega),
                  ← ih (k + 2) (by omega) (by omega)] at hsum
              exact hspec.2 k hk1 hk2 hsum
            · have hbig : b (m + 2) < b k + b (k + 1) + b (k + 2) :=
                b_sum_gt_of_ge (n := m + 1) (m := k) hm1 hk1 (by omega)
              omega
          obtain ⟨j, hj1, hbj⟩ := (b_mem_iff_not_sum hx_pos).mpr hnot_sum
          have hj_gt : m + 1 < j := by
            by_contra hle'
            push_neg at hle'
            rcases eq_or_lt_of_le hle' with rfl | hlt'
            · omega
            · have := b_strictMono_pos hj1 hlt'; omega
          have hj_lt : j < m + 2 := by
            by_contra hge'
            push_neg at hge'
            rcases eq_or_lt_of_le hge' with rfl | hlt'
            · omega
            · have := b_strictMono_pos (by omega) hlt'; omega
          omega
        omega

theorem d_eq_d_exp (n : ℕ) (hn : 1 ≤ n) : d n = d_exp n := by
  unfold d
  rw [a_eq_b n hn]
  unfold b
  have h1 : d_exp n ≤ (4 * n - 1) / 3 := by
    have := d_exp_le_one n; omega
  omega

/-! ## Section 6: Proofs of Conjectures 1, 2, and 3 -/

theorem conjecture_1_proof (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ (4 * n - 1) / 3 := by
  rw [a_eq_b n hn]
  unfold b
  exact Nat.sub_le _ _

private lemma S_eq_u_even (k : ℕ) : S k = u (2 * (k - 1)) := by
  unfold S
  have hu := eight_mul_u_even (k - 1)
  omega

private lemma E_eq_three_v_add_three (k : ℕ) (hk : 2 ≤ k) :
    E k = 3 * v (2 * (k - 2) + 1) + 3 := by
  unfold E
  have hv := eight_mul_v_odd (k - 2)
  have hpow : 9 ^ (k - 1) = 9 * 9 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this]; ring
  have h9 : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ 9 (by omega)
  omega

private lemma E_one : E 1 = 3 := by simp [E]
private lemma S_one : S 1 = 1 := by simp [S]

private lemma eight_mul_S (k : ℕ) :
    8 * S k = 7 * 9 ^ (k - 1) + 1 := by
  rw [S_eq_u_even k, eight_mul_u_even]

private lemma eight_mul_E (k : ℕ) (hk : 1 ≤ k) :
    8 * E k = 15 * 9 ^ (k - 1) + 9 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => simp [E]
    | succ t =>
      change 8 * E (t + 2) = 15 * 9 ^ (t + 1) + 9
      rw [E_eq_three_v_add_three (t + 2) (by omega)]
      have hv := eight_mul_v_odd t
      have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
      have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
      have hsub : t + 2 - 2 = t := by omega
      rw [hsub]
      omega

theorem conjecture_2_proof (k : ℕ) (hk : 1 ≤ k) :
    S k ≤ E k ∧
    E k - S k + 1 = 9 ^ (k - 1) + 2 ∧
    (∀ n, S k ≤ n → n ≤ E k → a n = (4 * n - 1) / 3) ∧
    (2 ≤ k → d (S k - 1) = 1) ∧
    d (E k + 1) = 1 ∧
    (2 ≤ k → E (k - 1) + 1 ≤ S k - 1 ∧ S k - 1 - E (k - 1) = 6 * 9 ^ (k - 2) - 2) := by
  have hS := eight_mul_S k
  have hE := eight_mul_E k hk
  have h9 : 1 ≤ 9 ^ (k - 1) := Nat.one_le_pow _ 9 (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · -- Inside stable block: a n = (4 * n - 1) / 3
    intro n hn1 hn2
    have hn_pos : 1 ≤ n := by omega
    suffices hd0 : d_exp n = 0 by
      rw [a_eq_b n hn_pos]; unfold b; omega
    by_cases hk1 : k = 1
    · subst hk1
      rw [S_one] at hn1; rw [E_one] at hn2
      interval_cases n <;> simp [d_exp_one, d_exp_two, d_exp_three]
    · set t := k - 2
      have hS_eq : S k = 3 * u (2 * t + 1) - 1 := by
        rw [S_eq_u_even k]
        have : 2 * (k - 1) = 2 * t + 2 := by omega
        rw [this, u_odd_succ]
      have hE_eq : E k = 3 * v (2 * t + 1) + 3 := E_eq_three_v_add_three k (by omega)
      have hu_pos := u_pos (2 * t + 1)
      have hvu := v_even_add_one_lt_u t
      by_cases hleft : n ≤ S k + 1
      · -- n ∈ {S k, S k + 1}
        set m := u (2 * t + 1) - 1
        have hm1 : 1 ≤ m := by omega
        have hrm : r_exp m = 1 := r_exp_even_gt (t := t) (by omega) (by omega)
        by_cases heq : n = S k
        · have : n = 3 * m + 2 := by omega
          rw [this, d_exp_3m_add_2 hm1, hrm]; simp
        · have : n = 3 * m + 3 := by omega
          rw [this, d_exp_3m_add_3 hm1]
      · -- n ∈ [3 * u (2t+1) + 1, 3 * v (2t+1) + 3]
        set m := (n - 1) / 3
        have hm1 : 1 ≤ m := by omega
        have hrm : r_exp m = 0 := r_exp_odd_le (t := t) (by omega) (by omega)
        have hrem : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
        rcases hrem with hq | hq | hq
        · have : n = 3 * m + 1 := by omega
          rw [this, d_exp_3m_add_1 hm1, hrm]; simp
        · have : n = 3 * m + 2 := by omega
          rw [this, d_exp_3m_add_2 hm1, hrm]; simp
        · have : n = 3 * m + 3 := by omega
          rw [this, d_exp_3m_add_3 hm1]
  · -- Left boundary: d (S k - 1) = 1 for k ≥ 2
    intro hk2
    set t := k - 2
    have hS_eq : S k = 3 * u (2 * t + 1) - 1 := by
      rw [S_eq_u_even k]
      have : 2 * (k - 1) = 2 * t + 2 := by omega
      rw [this, u_odd_succ]
    have hvu := v_even_add_one_lt_u t
    have hu_pos := u_pos (2 * t + 1)
    set m := u (2 * t + 1) - 1
    have hm1 : 1 ≤ m := by omega
    have hrm : r_exp m = 1 := r_exp_even_gt (t := t) (by omega) (by omega)
    have hSk1 : S k - 1 = 3 * m + 1 := by omega
    rw [d_eq_d_exp _ (by omega), hSk1, d_exp_3m_add_1 hm1, hrm]
    simp
  · -- Right boundary: d (E k + 1) = 1
    by_cases hk1 : k = 1
    · subst hk1
      rw [E_one, d_eq_d_exp 4 (by omega)]
      simpa [r_exp_one] using d_exp_3m_add_1 (m := 1) (by omega)
    · set t := k - 2
      have hE_eq : E k = 3 * v (2 * t + 1) + 3 := E_eq_three_v_add_three k (by omega)
      have hvu := v_odd_add_one_lt_u t
      set m := v (2 * t + 1) + 1
      have hm1 : 1 ≤ m := by omega
      have hrm : r_exp m = 1 := r_exp_odd_gt (t := t) (by omega) (by omega)
      have hEk1 : E k + 1 = 3 * m + 1 := by omega
      rw [d_eq_d_exp _ (by omega), hEk1, d_exp_3m_add_1 hm1, hrm]
      simp
  · -- Gap length for k ≥ 2
    intro hk2
    have hEprev := eight_mul_E (k - 1) (by omega)
    have hpow : 9 ^ (k - 1) = 9 * 9 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this]; ring
    have h9' : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ 9 (by omega)
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at hEprev
    omega

private lemma map_range_add (f : ℕ → ℕ) (a0 m n : ℕ) :
    (List.range (m + n)).map (fun i => f (a0 + i)) =
      (List.range m).map (fun i => f (a0 + i)) ++
      (List.range n).map (fun i => f (a0 + m + i)) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

private lemma map_range_three_mul (f : ℕ → ℕ) (a0 m : ℕ) (w : List ℕ)
    (hw : ∀ j < m, [f (a0 + 3 * j), f (a0 + 3 * j + 1), f (a0 + 3 * j + 2)] = w) :
    (List.range (3 * m)).map (fun i => f (a0 + i)) = repeatWord w m := by
  induction m generalizing a0 with
  | zero => simp [repeatWord]
  | succ m ih =>
    have h1 : 3 * (m + 1) = 3 + 3 * m := by omega
    rw [h1, map_range_add, repeatWord]
    congr 1
    · have h0 := hw 0 (by omega)
      simpa [List.range_succ] using h0
    · apply ih (a0 + 3)
      intro j hj
      have hj' := hw (j + 1) (by omega)
      have ha0 : a0 + 3 + 3 * j = a0 + 3 * (j + 1) := by omega
      rw [ha0]
      exact hj'

private lemma repeatWord_sum (w : List ℕ) (n : ℕ) :
    (repeatWord w n).sum = n * w.sum := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

private lemma four_dvd_nine_pow_sub_one (t : ℕ) : 4 ∣ 9 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
    refine ⟨9 * q + 2, ?_⟩
    have hpow : 9 ^ (t + 1) = 9 * 9 ^ t := by ring
    omega

private lemma d_triple {m : ℕ} (hm : 1 ≤ m) :
    [d (3 * m + 1), d (3 * m + 1 + 1), d (3 * m + 1 + 2)] =
      [if r_exp m = 0 then 0 else 1, if r_exp m = 2 then 1 else 0, 0] := by
  rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega,
      show 3 * m + 1 + 2 = 3 * m + 3 by omega,
      d_eq_d_exp _ (by omega), d_eq_d_exp _ (by omega), d_eq_d_exp _ (by omega),
      d_exp_3m_add_1 hm, d_exp_3m_add_2 hm, d_exp_3m_add_3 hm]

theorem conjecture_3_proof :
    (∀ n, 1 ≤ n → d n = 0 ∨ d n = 1) ∧
    (∀ k, 2 ≤ k →
      (List.range (S k - 1 - E (k - 1))).map (fun i => d (E (k - 1) + 1 + i)) = gapWord k) ∧
    (∀ k, 2 ≤ k → (gapWord k).sum = 3 * 9 ^ (k - 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- d n ∈ {0, 1}
    intro n hn
    rw [d_eq_d_exp n hn]
    have := d_exp_le_one n
    omega
  · -- Gap word identity
    intro k hk2
    set t := k - 2
    set A := (9 ^ t - 1) / 4
    set B := 9 ^ t
    set C := 3 * (9 ^ t - 1) / 4
    have hdiv := four_dvd_nine_pow_sub_one t
    have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
    have h4A : 4 * A = 9 ^ t - 1 := by
      obtain ⟨q, hq⟩ := hdiv; omega
    have h4C : 4 * C = 3 * (9 ^ t - 1) := by
      obtain ⟨q, hq⟩ := hdiv
      have : 3 * (9 ^ t - 1) = 4 * (3 * q) := by omega
      omega
    have hEprev : 8 * E (k - 1) = 15 * 9 ^ t + 9 := by
      have h := eight_mul_E (k - 1) (by omega)
      have hsub : k - 1 - 1 = t := by omega
      rw [hsub] at h
      exact h
    have hSk : 8 * S k = 63 * 9 ^ t + 1 := by
      have h := eight_mul_S k
      have hpow : 9 ^ (k - 1) = 9 * 9 ^ t := by
        have : k - 1 = t + 1 := by omega
        rw [this]; ring
      omega
    have hlen : S k - 1 - E (k - 1) = 3 * A + 3 * B + 3 * C + 1 := by omega
    have hE_div3 : ∃ m0, 1 ≤ m0 ∧ E (k - 1) + 1 = 3 * m0 + 1 ∧ 8 * m0 = 5 * 9 ^ t + 3 := by
      refine ⟨(5 * 9 ^ t + 3) / 8, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨m0, hm0_pos, hm0_eq, hm0_8⟩ := hE_div3
    have hu2t := eight_mul_u_even t
    have hv2t := eight_mul_v_even t
    have hu2t1 := eight_mul_u_odd t
    rw [hlen, map_range_add, map_range_add, map_range_add]
    unfold gapWord
    have ht_eq : k - 2 = t := rfl
    rw [ht_eq]
    congr 1
    · congr 1
      · congr 1
        · -- Part 1: repeatWord [1, 0, 0] A
          apply map_range_three_mul
          intro j hj
          have hm : 1 ≤ m0 + j := by omega
          have h1 : E (k - 1) + 1 + 3 * j = 3 * (m0 + j) + 1 := by omega
          have ht1 : 1 ≤ t := by
            by_contra ht0
            have ht_zero : t = 0 := by omega
            rw [ht_zero] at h4A
            omega
          have hvprev := eight_mul_v_odd (t - 1)
          have hpow9 : 9 ^ t = 9 * 9 ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega]
            ring
          have h9prev : 1 ≤ 9 ^ (t - 1) := Nat.one_le_pow _ 9 (by omega)
          have h2t : 2 * (t - 1) + 2 = 2 * t := by omega
          have hrm : r_exp (m0 + j) = 1 :=
            r_exp_odd_gt (t := t - 1) (by omega) (by rw [h2t]; omega)
          rw [h1, d_triple hm, hrm]
          simp
        · -- Part 2: repeatWord [1, 1, 0] B
          apply map_range_three_mul
          intro j hj
          have hm : 1 ≤ m0 + A + j := by omega
          have h1 : E (k - 1) + 1 + 3 * A + 3 * j = 3 * (m0 + A + j) + 1 := by omega
          have hrm : r_exp (m0 + A + j) = 2 :=
            r_exp_even_le (t := t) (by omega) (by omega)
          rw [h1, d_triple hm, hrm]
          simp
      · -- Part 3: repeatWord [1, 0, 0] C
        apply map_range_three_mul
        intro j hj
        have hm : 1 ≤ m0 + A + B + j := by omega
        have h1 : E (k - 1) + 1 + (3 * A + 3 * B) + 3 * j = 3 * (m0 + A + B + j) + 1 := by omega
        have hrm : r_exp (m0 + A + B + j) = 1 :=
          r_exp_even_gt (t := t) (by omega) (by omega)
        rw [h1, d_triple hm, hrm]
        simp
    · -- Part 4: trailing [1]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton]
      have hm : 1 ≤ m0 + A + B + C := by omega
      have h1 : E (k - 1) + 1 + (3 * A + 3 * B + 3 * C) + 0 = 3 * (m0 + A + B + C) + 1 := by omega
      have hrm : r_exp (m0 + A + B + C) = 1 :=
        r_exp_even_gt (t := t) (by omega) (by omega)
      rw [h1, d_eq_d_exp _ (by omega), d_exp_3m_add_1 hm, hrm]
      simp
  · -- Sum of gapWord k
    intro k hk2
    unfold gapWord
    simp only [List.sum_append, repeatWord_sum, List.sum_cons, List.sum_nil]
    have hdiv := four_dvd_nine_pow_sub_one (k - 2)
    have h9 : 1 ≤ 9 ^ (k - 2) := Nat.one_le_pow _ 9 (by omega)
    obtain ⟨q, hq⟩ := hdiv
    have h1 : (9 ^ (k - 2) - 1) / 4 = q := by omega
    have h2 : 3 * (9 ^ (k - 2) - 1) / 4 = 3 * q := by omega
    rw [h1, h2]
    omega

end ConjectureLab.OeisA394576
