import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace ConjectureLab.OeisA382814

/-- Direct simulation of the "Fibonachos" game from OEIS A382814:
- `m`: remaining nachos on the plate
- `i`: current 1-based Fibonacci index (resets to `1` whenever `Nat.fib i > m`)
- `p`: `true` if it is Player 1's turn, `false` if Player 2's turn
- `c`: nachos accumulated by Player 1 so far. -/
def fibonachosLoop (m i : ℕ) (p : Bool) (c : ℕ) : ℕ :=
  if h : m = 0 then c
  else
    let i' := if i = 0 ∨ Nat.fib i > m then 1 else i
    let step := Nat.fib i'
    let c' := if p then c + step else c
    fibonachosLoop (m - step) (i' + 1) (!p) c'
termination_by m
decreasing_by
  have hm : 0 < m := Nat.pos_of_ne_zero h
  have hstep : 0 < Nat.fib (if i = 0 ∨ Nat.fib i > m then 1 else i) := by
    split_ifs with hc
    · decide
    · push_neg at hc
      exact Nat.fib_pos.mpr (Nat.pos_of_ne_zero hc.1)
  exact Nat.sub_lt hm hstep

/-- OEIS A382814: number of nachos that the first player gets in the Fibonachos game
starting with `n` nachos. -/
def a (n : ℕ) : ℕ := fibonachosLoop n 1 true 0

/-- First-player advantage `D(n) = 2 * a(n) - n`. -/
def D (n : ℕ) : ℤ := 2 * (a n : ℤ) - (n : ℤ)

/-- Structurally recursive fuel-bounded version of `fibonachosLoop` for kernel evaluation. -/
private def fibonachosFuel : ℕ → ℕ → ℕ → Bool → ℕ → ℕ
  | 0, _, _, _, c => c
  | fuel + 1, m, i, p, c =>
    if m = 0 then c
    else
      let i' := if i = 0 ∨ Nat.fib i > m then 1 else i
      let step := Nat.fib i'
      let c' := if p then c + step else c
      fibonachosFuel fuel (m - step) (i' + 1) (!p) c'

private lemma fibonachosLoop_zero (i : ℕ) (p : Bool) (c : ℕ) :
    fibonachosLoop 0 i p c = c := by
  rw [fibonachosLoop]
  simp

private lemma fibonachosLoop_eq_fuel (fuel : ℕ) :
    ∀ (m i : ℕ) (p : Bool) (c : ℕ), m ≤ fuel →
      fibonachosLoop m i p c = fibonachosFuel fuel m i p c := by
  induction fuel with
  | zero =>
    intro m i p c hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [fibonachosLoop_zero, fibonachosFuel]
  | succ fuel ih =>
    intro m i p c hm
    by_cases hm0 : m = 0
    · subst hm0
      simp [fibonachosLoop_zero, fibonachosFuel]
    · rw [fibonachosLoop, fibonachosFuel]
      simp only [hm0, ↓reduceDIte, ↓reduceIte]
      set i' := if i = 0 ∨ Nat.fib i > m then 1 else i
      have hstep : 1 ≤ Nat.fib i' := by
        dsimp [i']
        split_ifs with hc
        · decide
        · push_neg at hc
          exact Nat.fib_pos.mpr (Nat.pos_of_ne_zero hc.1)
      exact ih (m - Nat.fib i') (i' + 1) (!p) (if p then c + Nat.fib i' else c) (by omega)

private lemma a_eq_fuel (n : ℕ) : a n = fibonachosFuel n n 1 true 0 :=
  fibonachosLoop_eq_fuel n n 1 true 0 (le_refl n)

private lemma D_eq_fuel (n : ℕ) : D n = 2 * (fibonachosFuel n n 1 true 0 : ℤ) - (n : ℤ) := by
  unfold D
  rw [a_eq_fuel]

private lemma fibonachosLoop_add_c (m : ℕ) :
    ∀ (i : ℕ) (p : Bool) (c d : ℕ),
      fibonachosLoop m i p (c + d) = fibonachosLoop m i p c + d := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i p c d
    by_cases hm : m = 0
    · subst hm; simp [fibonachosLoop_zero]
    · conv_lhs => rw [fibonachosLoop]
      conv_rhs => rw [fibonachosLoop]
      simp only [hm, ↓reduceDIte]
      set i' := if i = 0 ∨ Nat.fib i > m then 1 else i
      have hstep : 0 < Nat.fib i' := by
        dsimp [i']
        split_ifs with hc
        · decide
        · push_neg at hc
          exact Nat.fib_pos.mpr (Nat.pos_of_ne_zero hc.1)
      have hlt : m - Nat.fib i' < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) hstep
      cases p
      · exact ih _ hlt (i' + 1) true c d
      · simp only [↓reduceIte, Bool.not_true]
        have hcomm : c + d + Nat.fib i' = (c + Nat.fib i') + d := by omega
        rw [hcomm]
        exact ih _ hlt (i' + 1) false (c + Nat.fib i') d

private lemma fibonachosLoop_swap (m : ℕ) :
    ∀ (i : ℕ), fibonachosLoop m i true 0 + fibonachosLoop m i false 0 = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i
    by_cases hm : m = 0
    · subst hm; simp [fibonachosLoop_zero]
    · conv_lhs =>
        arg 1
        rw [fibonachosLoop]
      conv_lhs =>
        arg 2
        rw [fibonachosLoop]
      simp only [hm, ↓reduceDIte, ↓reduceIte, Bool.not_true, Bool.not_false, zero_add,
        Bool.false_eq_true]
      set i' := if i = 0 ∨ Nat.fib i > m then 1 else i
      have hstep_pos : 0 < Nat.fib i' := by
        dsimp [i']
        split_ifs with hc
        · decide
        · push_neg at hc
          exact Nat.fib_pos.mpr (Nat.pos_of_ne_zero hc.1)
      have hstep_le : Nat.fib i' ≤ m := by
        dsimp [i']
        split_ifs with hc
        · have : 1 ≤ m := Nat.pos_of_ne_zero hm
          simpa using this
        · push_neg at hc
          exact hc.2
      have hlt : m - Nat.fib i' < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) hstep_pos
      have hadd := fibonachosLoop_add_c (m - Nat.fib i') (i' + 1) false 0 (Nat.fib i')
      rw [zero_add] at hadd
      rw [hadd]
      have hrec := ih (m - Nat.fib i') hlt (i' + 1)
      omega

private lemma fibonachosLoop_reset (m i : ℕ) (p : Bool) (c : ℕ) (hi : m < Nat.fib i) :
    fibonachosLoop m i p c = fibonachosLoop m 1 p c := by
  by_cases hm : m = 0
  · subst hm; simp [fibonachosLoop_zero]
  · conv_lhs => rw [fibonachosLoop]
    conv_rhs => rw [fibonachosLoop]
    simp only [hm, ↓reduceDIte]
    have h1 : i = 0 ∨ Nat.fib i > m := Or.inr hi
    have h2 : ¬ ((1 : ℕ) = 0 ∨ Nat.fib 1 > m) := by
      simp only [Nat.fib_one, gt_iff_lt, not_or, not_lt]
      exact ⟨by omega, Nat.pos_of_ne_zero hm⟩
    simp [h1, h2]

/-- Nachos taken by Player 1 during `d` consecutive turns starting at Fibonacci index `i`
and player `p`, assuming no reset occurs. -/
private def phaseTake : ℕ → ℕ → Bool → ℕ
  | _, 0, _ => 0
  | i, d + 1, p => (if p then Nat.fib i else 0) + phaseTake (i + 1) d (!p)

private lemma phaseTake_succ_right (i d : ℕ) (p : Bool) :
    phaseTake i (d + 1) p =
      phaseTake i d p + (if (if d % 2 = 0 then p else !p) then Nat.fib (i + d) else 0) := by
  induction d generalizing i p with
  | zero => simp [phaseTake]
  | succ d ih =>
    conv_lhs => rw [phaseTake]
    conv_rhs => arg 1; rw [phaseTake]
    rw [ih (i + 1) (!p)]
    have hpar : (if (d + 1) % 2 = 0 then p else !p) = (if d % 2 = 0 then !p else !(!p)) := by
      have hmod : (d + 1) % 2 = 0 ↔ d % 2 ≠ 0 := by omega
      by_cases hd : d % 2 = 0 <;> cases p <;> simp [hd, hmod]
    have hidx : i + 1 + d = i + (d + 1) := by omega
    rw [hpar, hidx]
    omega

private lemma fibonachosLoop_phase (d : ℕ) :
    ∀ (i r : ℕ) (_ : 1 ≤ i) (p : Bool) (c : ℕ),
      fibonachosLoop (Nat.fib (i + d + 1) - Nat.fib (i + 1) + r) i p c =
        fibonachosLoop r (i + d) (if d % 2 = 0 then p else !p) (c + phaseTake i d p) := by
  induction d with
  | zero =>
    intro i r _ p c
    simp [phaseTake]
  | succ d ih =>
    intro i r hi p c
    have hidx1 : i + (d + 1) + 1 = (i + 1) + d + 1 := by omega
    have hidx2 : i + 2 = (i + 1) + 1 := by omega
    have hfib_le : Nat.fib (i + 2) ≤ Nat.fib ((i + 1) + d + 1) :=
      Nat.fib_mono (by omega)
    have hfib_eq : Nat.fib (i + 2) = Nat.fib (i + 1) + Nat.fib i := by
      rw [Nat.fib_add_two]; omega
    have hfib_i_pos : 1 ≤ Nat.fib i := Nat.fib_pos.mpr (by omega)
    rw [hidx1]
    have hm_ge : Nat.fib i ≤ Nat.fib ((i + 1) + d + 1) - Nat.fib (i + 1) + r := by omega
    have hm_ne : Nat.fib ((i + 1) + d + 1) - Nat.fib (i + 1) + r ≠ 0 := by omega
    have hnot_reset : ¬ (i = 0 ∨ Nat.fib i > Nat.fib ((i + 1) + d + 1) - Nat.fib (i + 1) + r) := by
      push_neg
      exact ⟨by omega, hm_ge⟩
    rw [fibonachosLoop]
    simp only [hm_ne, ↓reduceDIte, hnot_reset, ↓reduceIte]
    have hsub :
        Nat.fib ((i + 1) + d + 1) - Nat.fib (i + 1) + r - Nat.fib i =
          Nat.fib ((i + 1) + d + 1) - Nat.fib ((i + 1) + 1) + r := by
      rw [← hidx2]
      omega
    rw [hsub]
    rw [ih (i + 1) r (by omega) (!p) (if p then c + Nat.fib i else c)]
    have hidx : i + 1 + d = i + (d + 1) := by omega
    have hpar : (if d % 2 = 0 then !p else !(!p)) = (if (d + 1) % 2 = 0 then p else !p) := by
      have hmod : (d + 1) % 2 = 0 ↔ d % 2 ≠ 0 := by omega
      by_cases hd : d % 2 = 0 <;> cases p <;> simp [hd, hmod]
    have hc_eq :
        (if p then c + Nat.fib i else c) + phaseTake (i + 1) d (!p) =
          c + phaseTake i (d + 1) p := by
      cases p <;> simp [phaseTake, Nat.add_assoc]
    rw [hidx, hpar, hc_eq]

private lemma phaseTake_advantage (k : ℕ) (hk : 1 ≤ k) :
    2 * (phaseTake 1 k true : ℤ) - ((Nat.fib (k + 2) - 1 : ℕ) : ℤ) =
      if k % 2 = 1 then (Nat.fib (k - 1) : ℤ) + 1 else -((Nat.fib (k - 1) : ℤ)) + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      decide
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [phaseTake_succ_right 1 (k + 1) true]
      have hfib_step : Nat.fib (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 2) := by
        rw [show k + 4 = (k + 2) + 2 by omega, Nat.fib_add_two]; ring
      have hfib_cur : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := by
        rw [Nat.fib_add_two]; ring
      have hfib_ge1 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
      have hfib_ge1' : 1 ≤ Nat.fib (k + 4) := Nat.fib_pos.mpr (by omega)
      have hidx : 1 + (k + 1) = k + 2 := by omega
      have hidx3 : k + 1 + 2 = k + 3 := by omega
      have hidx4 : k + 1 + 1 + 2 = k + 4 := by omega
      have hm1 : k + 1 - 1 = k := by omega
      have hm2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hidx3, hm1] at hih
      rw [hidx, hidx4, hm2]
      by_cases hpar : (k + 1) % 2 = 1
      · have hpar0 : (k + 1) % 2 ≠ 0 := by omega
        have hpar2 : (k + 2) % 2 ≠ 1 := by omega
        simp only [hpar, ↓reduceIte, hpar0, Bool.not_true, Bool.false_eq_true, hpar2] at hih ⊢
        push_cast [hfib_ge1, hfib_ge1'] at hih ⊢
        have hfs : (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
          exact_mod_cast hfib_step
        have hfc : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
          exact_mod_cast hfib_cur
        omega
      · have hpar0 : (k + 1) % 2 = 0 := by omega
        have hpar2 : (k + 2) % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte, hpar0, hpar2] at hih ⊢
        push_cast [hfib_ge1, hfib_ge1'] at hih ⊢
        have hfs : (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
          exact_mod_cast hfib_step
        have hfc : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
          exact_mod_cast hfib_cur
        omega

/-- Exact phase recurrence for the first-player advantage `D(n) = 2 * a(n) - n`. -/
lemma D_recurrence (k r : ℕ) (hk : 1 ≤ k) (hr : r < Nat.fib (k + 1)) :
    D (Nat.fib (k + 2) - 1 + r) =
      if k % 2 = 1 then (Nat.fib (k - 1) : ℤ) + 1 - D r
      else -((Nat.fib (k - 1) : ℤ)) + 1 + D r := by
  have hphase := fibonachosLoop_phase k 1 r (by omega) true 0
  have h1 : 1 + k + 1 = k + 2 := by omega
  have h2 : 1 + k = k + 1 := by omega
  rw [h1, h2, Nat.fib_two, zero_add] at hphase
  simp only [Bool.not_true] at hphase
  have hreset := fibonachosLoop_reset r (k + 1) (if k % 2 = 0 then true else false)
    (phaseTake 1 k true) hr
  have hadd := fibonachosLoop_add_c r 1 (if k % 2 = 0 then true else false) 0 (phaseTake 1 k true)
  rw [zero_add] at hadd
  have ha : a (Nat.fib (k + 2) - 1 + r) =
      fibonachosLoop r 1 (if k % 2 = 0 then true else false) 0 + phaseTake 1 k true := by
    unfold a
    rw [hphase, hreset, hadd]
  have hadv := phaseTake_advantage k hk
  unfold D
  rw [ha]
  by_cases hpar : k % 2 = 1
  · have hpar0 : k % 2 ≠ 0 := by omega
    simp only [hpar, ↓reduceIte, hpar0] at hadv ⊢
    have hswap := fibonachosLoop_swap r 1
    have hswapZ : (a r : ℤ) + (fibonachosLoop r 1 false 0 : ℤ) = (r : ℤ) := by
      unfold a
      exact_mod_cast hswap
    push_cast
    omega
  · have hpar0 : k % 2 = 0 := by omega
    simp only [hpar, ↓reduceIte, hpar0] at hadv ⊢
    change 2 * ((a r : ℤ) + (phaseTake 1 k true : ℤ)) - ((Nat.fib (k + 2) - 1 + r : ℕ) : ℤ) = _
    push_cast
    omega

/-- Base case `m = 8`: for all `n < F(8) = 21`, `|D(n)| ≤ F(6) - 2 = 6`. -/
private lemma abs_D_le_m8 : ∀ n : Fin 21, |D n.val| ≤ 6 := by
  intro n
  rw [D_eq_fuel]
  revert n
  decide

/-- Base case `m = 9`: for all `n < F(9) = 34`, `|D(n)| ≤ F(7) - 2 = 11`. -/
private lemma abs_D_le_m9 : ∀ n : Fin 34, |D n.val| ≤ 11 := by
  intro n
  rw [D_eq_fuel]
  revert n
  decide

/-- Key inductive bound: for all `m ≥ 8` and all `n < F(m)`, `|D(n)| ≤ F(m - 2) - 2`. -/
lemma abs_D_le (m : ℕ) (hm : 8 ≤ m) :
    ∀ n < Nat.fib m, |D n| ≤ (Nat.fib (m - 2) : ℤ) - 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n hn
    by_cases h8 : m = 8
    · subst h8
      simpa using abs_D_le_m8 ⟨n, hn⟩
    · by_cases h9 : m = 9
      · subst h9
        simpa using abs_D_le_m9 ⟨n, hn⟩
      · have hm10 : 10 ≤ m := by omega
        by_cases hlt1 : n < Nat.fib (m - 1)
        · have hprev := ih (m - 1) (by omega) (by omega) n hlt1
          have hmono : Nat.fib (m - 1 - 2) ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
          omega
        · by_cases hlt2 : n < Nat.fib m - 1
          · -- Case 2: F(m-1) - 1 ≤ n ≤ F(m) - 2, so n = (F(m-1) - 1) + r with r < F(m-2)
            set k := m - 3
            have hk : 1 ≤ k := by omega
            have hk2 : k + 2 = m - 1 := by omega
            have hk1 : k + 1 = m - 2 := by omega
            have hkm1 : k - 1 = m - 4 := by omega
            set r := n - (Nat.fib (m - 1) - 1)
            have hfib_m : Nat.fib m = Nat.fib (m - 1) + Nat.fib (m - 2) := by
              have : m = (m - 2) + 2 := by omega
              conv_lhs => rw [this, Nat.fib_add_two]
              have : m - 2 + 1 = m - 1 := by omega
              rw [this]; omega
            have hfib_m1_pos : 1 ≤ Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
            have hr_lt : r < Nat.fib (k + 1) := by rw [hk1]; omega
            have hn_eq : n = Nat.fib (k + 2) - 1 + r := by rw [hk2]; omega
            have hrec := D_recurrence k r hk hr_lt
            rw [← hn_eq, hkm1] at hrec
            have hih_r := ih (m - 2) (by omega) (by omega) r (by rw [← hk1]; exact hr_lt)
            have hm4_eq : m - 2 - 2 = m - 4 := by omega
            rw [hm4_eq] at hih_r
            have hfib_m2 : Nat.fib (m - 2) = 2 * Nat.fib (m - 4) + Nat.fib (m - 5) := by
              have h1 : Nat.fib (m - 2) = Nat.fib (m - 3) + Nat.fib (m - 4) := by
                have : m - 2 = (m - 4) + 2 := by omega
                conv_lhs => rw [this, Nat.fib_add_two]
                have : m - 4 + 1 = m - 3 := by omega
                rw [this]; omega
              have h2 : Nat.fib (m - 3) = Nat.fib (m - 4) + Nat.fib (m - 5) := by
                have : m - 3 = (m - 5) + 2 := by omega
                conv_lhs => rw [this, Nat.fib_add_two]
                have : m - 5 + 1 = m - 4 := by omega
                rw [this]; omega
              omega
            have hfib_m5 : 1 ≤ Nat.fib (m - 5) := Nat.fib_pos.mpr (by omega)
            rw [hrec]
            split_ifs <;>
            · rw [abs_le] at hih_r ⊢
              omega
          · -- Case 3: n = F(m) - 1
            have hn_eq : n = Nat.fib ((m - 2) + 2) - 1 + 0 := by
              have : m - 2 + 2 = m := by omega
              rw [this]; omega
            have hrec := D_recurrence (m - 2) 0 (by omega) (Nat.fib_pos.mpr (by omega))
            rw [← hn_eq] at hrec
            have hD0 : D 0 = 0 := by rw [D_eq_fuel]; decide
            rw [hD0] at hrec
            have hfib_diff : Nat.fib (m - 2) = Nat.fib (m - 3) + Nat.fib (m - 4) := by
              have : m - 2 = (m - 4) + 2 := by omega
              conv_lhs => rw [this, Nat.fib_add_two]
              have : m - 4 + 1 = m - 3 := by omega
              rw [this]; omega
            have hfib_m4 : 3 ≤ Nat.fib (m - 4) := by
              have : Nat.fib 6 ≤ Nat.fib (m - 4) := Nat.fib_mono (by omega)
              have h6 : Nat.fib 6 = 8 := by decide
              omega
            have hm3 : m - 2 - 1 = m - 3 := by omega
            rw [hm3] at hrec
            rw [hrec]
            split_ifs <;>
            · rw [abs_le]
              omega

/-- Sign determination for `n > 32` in interval `[F(m) - 1, F(m+1) - 2]`. -/
lemma D_sign_in_interval (m n : ℕ) (hm : 9 ≤ m)
    (hlo : Nat.fib m - 1 ≤ n) (hhi : n ≤ Nat.fib (m + 1) - 2) :
    (Odd m → 0 < D n) ∧ (¬ Odd m → D n < 0) := by
  set k := m - 2
  have hk : 1 ≤ k := by omega
  have hk2 : k + 2 = m := by omega
  have hk1 : k + 1 = m - 1 := by omega
  have hkm1 : k - 1 = m - 3 := by omega
  set r := n - (Nat.fib m - 1)
  have hfib_m1 : Nat.fib (m + 1) = Nat.fib m + Nat.fib (m - 1) := by
    have : m + 1 = (m - 1) + 2 := by omega
    conv_lhs => rw [this, Nat.fib_add_two]
    have : m - 1 + 1 = m := by omega
    rw [this]; omega
  have hfib_m_pos : 1 ≤ Nat.fib m := Nat.fib_pos.mpr (by omega)
  have hfib_m1_pos : 1 ≤ Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
  have hr_lt : r < Nat.fib (k + 1) := by rw [hk1]; omega
  have hn_eq : n = Nat.fib (k + 2) - 1 + r := by rw [hk2]; omega
  have hrec := D_recurrence k r hk hr_lt
  rw [← hn_eq, hkm1] at hrec
  have hbound := abs_D_le (m - 1) (by omega) r (by rw [← hk1]; exact hr_lt)
  have hm3_eq : m - 1 - 2 = m - 3 := by omega
  rw [hm3_eq, abs_le] at hbound
  constructor
  · intro hodd
    have hk_odd : k % 2 = 1 := by
      rcases hodd with ⟨t, ht⟩
      omega
    rw [hrec]
    simp only [hk_odd, ↓reduceIte]
    omega
  · intro heven
    have hk_even : k % 2 ≠ 1 := by
      intro h1
      apply heven
      exact ⟨(m - 1) / 2, by omega⟩
    rw [hrec]
    simp only [hk_even, ↓reduceIte]
    omega

/-- Every `n > 32` belongs to `[F(m) - 1, F(m+1) - 2]` for some `m ≥ 9`. -/
lemma exists_fib_interval (n : ℕ) (hn : 32 < n) :
    ∃ m : ℕ, 9 ≤ m ∧ Nat.fib m - 1 ≤ n ∧ n ≤ Nat.fib (m + 1) - 2 := by
  have hex : ∃ m : ℕ, n + 2 ≤ Nat.fib (m + 1) := by
    refine ⟨n + 2, ?_⟩
    have hge : ∀ t : ℕ, t ≤ Nat.fib (t + 1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        cases t with
        | zero => simp
        | succ t =>
          have h2 : Nat.fib (t + 1 + 1 + 1) = Nat.fib (t + 1 + 1) + Nat.fib (t + 1) := by
            rw [show t + 1 + 1 + 1 = (t + 1) + 2 by omega, Nat.fib_add_two]; ring
          have hp : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.mpr (by omega)
          omega
    have h1 := hge (n + 2)
    simpa [Nat.add_assoc] using h1
  let m := Nat.find hex
  have hm_spec : n + 2 ≤ Nat.fib (m + 1) := Nat.find_spec hex
  have hm_ge9 : 9 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hmono : Nat.fib (m + 1) ≤ Nat.fib 9 := Nat.fib_mono (by omega)
    have h9 : Nat.fib 9 = 34 := by decide
    omega
  have hprev : ¬ (n + 2 ≤ Nat.fib m) := by
    have := Nat.find_min hex (m := m - 1) (by omega)
    have hsub : m - 1 + 1 = m := by omega
    rwa [hsub] at this
  exact ⟨m, hm_ge9, by omega, by omega⟩

/-- Intervals `[F(m) - 1, F(m+1) - 2]` for `m ≥ 3` are pairwise disjoint. -/
lemma fib_interval_unique {m₁ m₂ n : ℕ} (hn : 32 < n)
    (h1 : Nat.fib m₁ - 1 ≤ n ∧ n ≤ Nat.fib (m₁ + 1) - 2)
    (h2 : Nat.fib m₂ - 1 ≤ n ∧ n ≤ Nat.fib (m₂ + 1) - 2) :
    m₁ = m₂ := by
  have hm1_ge9 : 9 ≤ m₁ := by
    by_contra hlt; push_neg at hlt
    have : Nat.fib (m₁ + 1) ≤ Nat.fib 9 := Nat.fib_mono (by omega)
    have h9 : Nat.fib 9 = 34 := by decide
    omega
  have hm2_ge9 : 9 ≤ m₂ := by
    by_contra hlt; push_neg at hlt
    have : Nat.fib (m₂ + 1) ≤ Nat.fib 9 := Nat.fib_mono (by omega)
    have h9 : Nat.fib 9 = 34 := by decide
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : Nat.fib (m₁ + 1) ≤ Nat.fib m₂ := Nat.fib_mono (by omega)
    have hp : 2 ≤ Nat.fib (m₁ + 1) := by
      have : Nat.fib 9 ≤ Nat.fib (m₁ + 1) := Nat.fib_mono (by omega)
      have h9 : Nat.fib 9 = 34 := by decide
      omega
    omega
  · have : Nat.fib (m₂ + 1) ≤ Nat.fib m₁ := Nat.fib_mono (by omega)
    have hp : 2 ≤ Nat.fib (m₂ + 1) := by
      have : Nat.fib 9 ≤ Nat.fib (m₂ + 1) := Nat.fib_mono (by omega)
      have h9 : Nat.fib 9 = 34 := by decide
      omega
    omega

/-- Small cases `1 ≤ n ≤ 32` for the equality conjecture. -/
private lemma equality_small :
    ∀ n : Fin 33, 1 ≤ n.val →
      (2 * a n.val = n.val ↔ n.val = 2 ∨ n.val = 8 ∨ n.val = 10 ∨ n.val = 32) := by
  intro n
  rw [a_eq_fuel]
  revert n
  decide

theorem kagey_equality_conjecture_proof (n : ℕ) (hn : 1 ≤ n) :
    2 * a n = n ↔ n = 2 ∨ n = 8 ∨ n = 10 ∨ n = 32 := by
  by_cases hle : n ≤ 32
  · exact equality_small ⟨n, by omega⟩ hn
  · have hgt : 32 < n := by omega
    obtain ⟨m, hm9, hlo, hhi⟩ := exists_fib_interval n hgt
    have ⟨hodd, heven⟩ := D_sign_in_interval m n hm9 hlo hhi
    have hDne : D n ≠ 0 := by
      by_cases ho : Odd m
      · exact ne_of_gt (hodd ho)
      · exact ne_of_lt (heven ho)
    constructor
    · intro heq
      exfalso
      apply hDne
      unfold D
      omega
    · intro hmem
      omega

theorem kagey_sign_conjecture_proof (n : ℕ) (hn : 32 < n) :
    2 * a n > n ↔ ∃ m : ℕ, Odd m ∧ Nat.fib m - 1 ≤ n ∧ n ≤ Nat.fib (m + 1) - 2 := by
  obtain ⟨m, hm9, hlo, hhi⟩ := exists_fib_interval n hn
  have ⟨hodd, heven⟩ := D_sign_in_interval m n hm9 hlo hhi
  constructor
  · intro hgt
    have hDpos : 0 < D n := by unfold D; omega
    have hm_odd : Odd m := by
      by_contra hno
      have := heven hno
      omega
    exact ⟨m, hm_odd, hlo, hhi⟩
  · rintro ⟨m', hm'_odd, hlo', hhi'⟩
    have hm_eq : m = m' := fib_interval_unique hn ⟨hlo, hhi⟩ ⟨hlo', hhi'⟩
    subst hm_eq
    have hDpos := hodd hm'_odd
    unfold D at hDpos
    omega

end ConjectureLab.OeisA382814
