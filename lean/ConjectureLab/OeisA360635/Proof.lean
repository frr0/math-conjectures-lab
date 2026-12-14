import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Tactic

namespace ConjectureLab.OeisA360635

/-- The integer partition function `p(n)` (OEIS A000041). -/
noncomputable def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- First forward difference `p(k + 1) - p(k)`. -/
noncomputable def delta (k : ℕ) : ℕ := p (k + 1) - p k

/-- Partitions of `n` containing no part equal to `1`. -/
def noOnes (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun π => 1 ∉ π.parts

/-- Partitions of `n` containing at least one part equal to `1`. -/
def hasOne (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun π => 1 ∈ π.parts

/-- Adding a part `1` gives a bijection between `Partition k` and `hasOne (k + 1)`. -/
private def addOneEquiv (k : ℕ) : Nat.Partition k ≃ {π : Nat.Partition (k + 1) // 1 ∈ π.parts} where
  toFun π :=
    ⟨{ parts := 1 ::ₘ π.parts
       parts_pos := by
         intro i hi
         rcases Multiset.mem_cons.1 hi with rfl | hi'
         · omega
         · exact π.parts_pos hi'
       parts_sum := by simp [π.parts_sum, add_comm] },
     Multiset.mem_cons_self 1 π.parts⟩
  invFun π :=
    { parts := π.1.parts.erase 1
      parts_pos := fun hi => π.1.parts_pos (Multiset.mem_of_mem_erase hi)
      parts_sum := by
        have h := Multiset.sum_cons 1 (π.1.parts.erase 1)
        rw [Multiset.cons_erase π.2, π.1.parts_sum] at h
        omega }
  left_inv π := by
    ext
    simp
  right_inv π := by
    ext
    simp [Multiset.cons_erase π.2]

/-- `p (k + 1) = p k + (noOnes (k + 1)).card`, so `delta k = (noOnes (k + 1)).card`. -/
theorem delta_eq_card_noOnes (k : ℕ) : delta k = (noOnes (k + 1)).card := by
  have hdisj : Disjoint (hasOne (k + 1)) (noOnes (k + 1)) := by
    unfold hasOne noOnes
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    exact h2 h1
  have hunion : hasOne (k + 1) ∪ noOnes (k + 1) = Finset.univ := by
    ext π
    simp [hasOne, noOnes, em]
  have hcard : p (k + 1) = (hasOne (k + 1)).card + (noOnes (k + 1)).card := by
    unfold p
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hhas : (hasOne (k + 1)).card = p k := by
    unfold p hasOne
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (addOneEquiv k)).symm
  unfold delta
  omega

/-- Every part of a partition in `noOnes n` is at least `2`. -/
private theorem parts_ge_two {n : ℕ} {π : Nat.Partition n} (h : π ∈ noOnes n)
    {i : ℕ} (hi : i ∈ π.parts) : 2 ≤ i := by
  have hpos := π.parts_pos hi
  have hne : i ≠ 1 := by
    rintro rfl
    exact (Finset.mem_filter.1 h).2 hi
  omega

/-- The maximum part of a partition of `n ≥ 1`. -/
private def maxPart {n : ℕ} (hn : 0 < n) (π : Nat.Partition n) : ℕ :=
  π.parts.toFinset.max' (by
    rw [Multiset.toFinset_nonempty]
    intro hemp
    have := π.parts_sum
    rw [hemp] at this
    simp at this
    omega)

private theorem maxPart_mem {n : ℕ} (hn : 0 < n) (π : Nat.Partition n) :
    maxPart hn π ∈ π.parts :=
  Multiset.mem_toFinset.1 (Finset.max'_mem _ _)

private theorem le_maxPart {n : ℕ} (hn : 0 < n) (π : Nat.Partition n) {x : ℕ}
    (hx : x ∈ π.parts) : x ≤ maxPart hn π :=
  Finset.le_max' _ x (Multiset.mem_toFinset.2 hx)

/-- Incrementing one copy of the largest part sends `noOnes n` to `noOnes (n + 1)`. -/
private def bumpMax {n : ℕ} (hn : 0 < n) (π : {π : Nat.Partition n // π ∈ noOnes n}) :
    {τ : Nat.Partition (n + 1) // τ ∈ noOnes (n + 1)} :=
  let M := maxPart hn π.1
  let hM : M ∈ π.1.parts := maxPart_mem hn π.1
  ⟨{ parts := (M + 1) ::ₘ (π.1.parts.erase M)
     parts_pos := by
       intro i hi
       rcases Multiset.mem_cons.1 hi with rfl | hi'
       · omega
       · exact π.1.parts_pos (Multiset.mem_of_mem_erase hi')
     parts_sum := by
       have hsum := Multiset.sum_cons M (π.1.parts.erase M)
       rw [Multiset.cons_erase hM, π.1.parts_sum] at hsum
       rw [Multiset.sum_cons]
       omega },
   by
     rw [noOnes, Finset.mem_filter]
     refine ⟨Finset.mem_univ _, ?_⟩
     intro h1
     rcases Multiset.mem_cons.1 h1 with hM1 | h1'
     · have hge2 : 2 ≤ M := parts_ge_two π.2 hM
       omega
     · exact (Finset.mem_filter.1 π.2).2 (Multiset.mem_of_mem_erase h1')⟩

/-- The maximum part of `bumpMax π` is `maxPart π + 1`. -/
private theorem maxPart_bumpMax {n : ℕ} (hn : 0 < n) (π : {π : Nat.Partition n // π ∈ noOnes n}) :
    maxPart (by omega : 0 < n + 1) (bumpMax hn π).1 = maxPart hn π.1 + 1 := by
  apply le_antisymm
  · have hmem : maxPart (by omega : 0 < n + 1) (bumpMax hn π).1 ∈
        (maxPart hn π.1 + 1) ::ₘ (π.1.parts.erase (maxPart hn π.1)) :=
      maxPart_mem (by omega : 0 < n + 1) (bumpMax hn π).1
    rcases Multiset.mem_cons.1 hmem with h | h
    · omega
    · have hle := le_maxPart hn π.1 (Multiset.mem_of_mem_erase h)
      omega
  · exact le_maxPart (by omega : 0 < n + 1) (bumpMax hn π).1 (Multiset.mem_cons_self _ _)

/-- The maximum part of `bumpMax π` occurs with multiplicity exactly `1`. -/
private theorem count_maxPart_bumpMax {n : ℕ} (hn : 0 < n)
    (π : {π : Nat.Partition n // π ∈ noOnes n}) :
    (bumpMax hn π).1.parts.count (maxPart (by omega : 0 < n + 1) (bumpMax hn π).1) = 1 := by
  rw [maxPart_bumpMax]
  simp only [bumpMax, Multiset.count_cons_self]
  have hnotmem : maxPart hn π.1 + 1 ∉ π.1.parts.erase (maxPart hn π.1) := by
    intro hmem
    have hle := le_maxPart hn π.1 (Multiset.mem_of_mem_erase hmem)
    omega
  rw [Multiset.count_eq_zero.2 hnotmem]

/-- `bumpMax` is injective: the unique maximum part identifies `M + 1` and hence `π`. -/
private theorem bumpMax_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (bumpMax hn) := by
  intro π₁ π₂ heq
  have hmax : maxPart hn π₁.1 = maxPart hn π₂.1 := by
    have h1 := maxPart_bumpMax hn π₁
    have h2 := maxPart_bumpMax hn π₂
    rw [heq] at h1
    omega
  have hparts : (maxPart hn π₁.1 + 1) ::ₘ (π₁.1.parts.erase (maxPart hn π₁.1)) =
      (maxPart hn π₂.1 + 1) ::ₘ (π₂.1.parts.erase (maxPart hn π₂.1)) :=
    congrArg (fun x => x.1.parts) heq
  rw [hmax] at hparts
  have herase : π₁.1.parts.erase (maxPart hn π₁.1) = π₂.1.parts.erase (maxPart hn π₂.1) := by
    rw [hmax]
    exact (Multiset.cons_inj_right _).1 hparts
  apply Subtype.ext
  apply Nat.Partition.ext
  calc
    π₁.1.parts = maxPart hn π₁.1 ::ₘ (π₁.1.parts.erase (maxPart hn π₁.1)) :=
      (Multiset.cons_erase (maxPart_mem hn π₁.1)).symm
    _ = maxPart hn π₂.1 ::ₘ (π₂.1.parts.erase (maxPart hn π₂.1)) := by
      rw [herase, hmax]
    _ = π₂.1.parts := Multiset.cons_erase (maxPart_mem hn π₂.1)

/-- `delta` is nondecreasing for all `k : ℕ`. -/
theorem delta_mono (k : ℕ) : delta k ≤ delta (k + 1) := by
  rw [delta_eq_card_noOnes, delta_eq_card_noOnes]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (bumpMax (by omega)) (bumpMax_injective (by omega))

/-- For every `m ≥ 8`, there is a partition in `noOnes m` whose largest part occurs at least twice. -/
private theorem exists_repeated_max {m : ℕ} (hm : 8 ≤ m) :
    ∃ τ : {τ : Nat.Partition m // τ ∈ noOnes m},
      2 ≤ τ.1.parts.count (maxPart (by omega : 0 < m) τ.1) := by
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · -- Even case: `m = 2 * j` with `j ≥ 4`, use `j` copies of `2`.
    have hj : 4 ≤ j := by omega
    let τ : Nat.Partition (2 * j) :=
      { parts := Multiset.replicate j 2
        parts_pos := by
          intro i hi
          rw [Multiset.mem_replicate] at hi
          omega
        parts_sum := by simp [mul_comm] }
    have hτ : τ ∈ noOnes (2 * j) := by
      rw [noOnes, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h1
      rw [Multiset.mem_replicate] at h1
      omega
    refine ⟨⟨τ, hτ⟩, ?_⟩
    have hmax : maxPart (by omega : 0 < 2 * j) τ = 2 := by
      have hmem := maxPart_mem (by omega : 0 < 2 * j) τ
      simp only [τ, Multiset.mem_replicate] at hmem
      exact hmem.2
    rw [hmax]
    simp only [τ, Multiset.count_replicate_self]
    omega
  · -- Odd case: `m = 2 * j + 1` with `j ≥ 4`, use three `3`s and `j - 4` copies of `2`.
    have hj : 4 ≤ j := by omega
    let t := j - 4
    let parts : Multiset ℕ := Multiset.replicate 3 3 + Multiset.replicate t 2
    let τ : Nat.Partition (2 * j + 1) :=
      { parts := parts
        parts_pos := by
          intro i hi
          simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at hi
          omega
        parts_sum := by
          simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          omega }
    have hτ : τ ∈ noOnes (2 * j + 1) := by
      rw [noOnes, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h1
      simp only [τ, parts, Multiset.mem_add, Multiset.mem_replicate] at h1
      omega
    refine ⟨⟨τ, hτ⟩, ?_⟩
    have h3mem : 3 ∈ τ.parts := by
      simp [τ, parts]
    have hmax : maxPart (by omega : 0 < 2 * j + 1) τ = 3 := by
      apply le_antisymm
      · have hmem : maxPart (by omega : 0 < 2 * j + 1) τ ∈ parts :=
          maxPart_mem (by omega : 0 < 2 * j + 1) τ
        simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact le_maxPart (by omega : 0 < 2 * j + 1) τ h3mem
    rw [hmax]
    simp only [τ, parts, Multiset.count_add, Multiset.count_replicate_self]
    omega

/-- `delta` is strictly increasing for `k ≥ 6` (i.e. `delta k < delta (k + 1)`). -/
theorem delta_strict_mono {k : ℕ} (hk : 6 ≤ k) : delta k < delta (k + 1) := by
  rw [delta_eq_card_noOnes, delta_eq_card_noOnes]
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  obtain ⟨τ, hτ⟩ := exists_repeated_max (m := k + 2) (by omega)
  have hnot_surj : ¬ Function.Surjective (bumpMax (n := k + 1) (by omega)) := by
    intro hsurj
    obtain ⟨π, hπ⟩ := hsurj τ
    have h1 := count_maxPart_bumpMax (n := k + 1) (by omega) π
    rw [hπ] at h1
    omega
  have hle := Fintype.card_le_of_injective (bumpMax (n := k + 1) (by omega))
    (bumpMax_injective (by omega))
  have hne : Fintype.card {x : Nat.Partition (k + 1) // x ∈ noOnes (k + 1)} ≠
      Fintype.card {x : Nat.Partition (k + 2) // x ∈ noOnes (k + 2)} := by
    intro heq
    have hbij := (Fintype.bijective_iff_injective_and_card (bumpMax (n := k + 1) (by omega))).2
      ⟨bumpMax_injective (by omega), heq⟩
    exact hnot_surj hbij.2
  exact lt_of_le_of_ne hle hne

/-- Helper: `delta` is monotone on all `ℕ`. -/
theorem delta_le_of_le {i j : ℕ} (hij : i ≤ j) : delta i ≤ delta j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (delta_mono _)

/-- `delta (n + 6) ≥ n`, proving the existence of `a(n)` for every `n : ℕ`. -/
theorem exists_delta_ge (n : ℕ) : ∃ k : ℕ, n ≤ delta k := by
  refine ⟨n + 6, ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt : delta (n + 6) < delta (n + 1 + 6) := by
      simpa [show n + 6 + 1 = n + 1 + 6 by omega] using delta_strict_mono (k := n + 6) (by omega)
    omega

/-- **OEIS A360635**: the smallest nonnegative integer `k` with `p(k + 1) - p(k) ≥ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.find (exists_delta_ge n)

/-- Classification of multisets of integers `≥ 2` with sum `≤ 7`. -/
private theorem classify_ge_two (s : Multiset ℕ) (h : ∀ x ∈ s, 2 ≤ x) :
    (s.sum = 1 → False) ∧
    (s.sum = 2 → s = {2}) ∧
    (s.sum = 3 → s = {3}) ∧
    (s.sum = 4 → s = {4} ∨ s = {2, 2}) ∧
    (s.sum = 5 → s = {5} ∨ s = {3, 2}) ∧
    (s.sum = 6 → s = {6} ∨ s = {4, 2} ∨ s = {3, 3} ∨ s = {2, 2, 2}) ∧
    (s.sum = 7 → s = {7} ∨ s = {5, 2} ∨ s = {4, 3} ∨ s = {3, 2, 2}) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | @cons x s ih =>
    have hx : 2 ≤ x := h x (Multiset.mem_cons_self x s)
    have hs : ∀ y ∈ s, 2 ≤ y := fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := ih hs
    have hzero : s.sum = 0 → s = 0 := fun h0 =>
      Multiset.eq_zero_of_forall_not_mem fun y hy => by
        have hy2 := hs y hy
        have hy0 := Multiset.sum_eq_zero_iff.1 h0 y hy
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hsum; rw [Multiset.sum_cons] at hsum; omega
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have : x = 2 ∧ s.sum = 0 := by omega
      rw [this.1, hzero this.2]; rfl
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have hxle : x ≤ 3 := by omega
      interval_cases x
      · exact (h1 (by omega)).elim
      · rw [hzero (by omega)]; rfl
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have hxle : x ≤ 4 := by omega
      interval_cases x
      · right; rw [h2 (by omega)]; rfl
      · exact (h1 (by omega)).elim
      · left; rw [hzero (by omega)]; rfl
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have hxle : x ≤ 5 := by omega
      interval_cases x
      · right; rw [h3 (by omega)]; exact Multiset.cons_swap 2 3 0
      · right; rw [h2 (by omega)]; rfl
      · exact (h1 (by omega)).elim
      · left; rw [hzero (by omega)]; rfl
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have hxle : x ≤ 6 := by omega
      interval_cases x
      · rcases h4 (by omega) with rfl | rfl
        · right; left; exact Multiset.cons_swap 2 4 0
        · right; right; right; rfl
      · right; right; left; rw [h3 (by omega)]; rfl
      · right; left; rw [h2 (by omega)]; rfl
      · exact (h1 (by omega)).elim
      · left; rw [hzero (by omega)]; rfl
    · intro hsum; rw [Multiset.sum_cons] at hsum
      have hxle : x ≤ 7 := by omega
      interval_cases x
      · rcases h5 (by omega) with rfl | rfl
        · right; left; exact Multiset.cons_swap 2 5 0
        · right; right; right; exact Multiset.cons_swap 2 3 {2}
      · rcases h4 (by omega) with rfl | rfl
        · right; right; left; exact Multiset.cons_swap 3 4 0
        · right; right; right; rfl
      · right; right; left; rw [h3 (by omega)]; rfl
      · right; left; rw [h2 (by omega)]; rfl
      · exact (h1 (by omega)).elim
      · left; rw [hzero (by omega)]; rfl

/-- Helper to construct a partition in `noOnes n` from a multiset of parts `≥ 2`. -/
private def mkNoOne (n : ℕ) (s : Multiset ℕ) (hge : ∀ x ∈ s, 2 ≤ x) (hsum : s.sum = n) :
    Nat.Partition n :=
  { parts := s
    parts_pos := fun hi => by have := hge _ hi; omega
    parts_sum := hsum }

private theorem mkNoOne_mem {n : ℕ} {s : Multiset ℕ} (hge : ∀ x ∈ s, 2 ≤ x) (hsum : s.sum = n) :
    mkNoOne n s hge hsum ∈ noOnes n := by
  rw [noOnes, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro h1
  have := hge 1 h1
  omega

private theorem delta_0 : delta 0 = 0 := by
  rw [delta_eq_card_noOnes]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro π hπ
  exact (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).1 π.parts_sum

private theorem delta_1 : delta 1 = 1 := by
  rw [delta_eq_card_noOnes]
  let π2 := mkNoOne 2 {2} (by simp) (by simp)
  have heq : noOnes 2 = {π2} := by
    ext π
    simp only [Finset.mem_singleton]
    constructor
    · intro hπ
      apply Nat.Partition.ext
      exact (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.1 π.parts_sum
    · rintro rfl
      exact mkNoOne_mem _ _
  rw [heq]; simp

private theorem delta_2 : delta 2 = 1 := by
  rw [delta_eq_card_noOnes]
  let π3 := mkNoOne 3 {3} (by simp) (by simp)
  have heq : noOnes 3 = {π3} := by
    ext π
    simp only [Finset.mem_singleton]
    constructor
    · intro hπ
      apply Nat.Partition.ext
      exact (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.2.1 π.parts_sum
    · rintro rfl
      exact mkNoOne_mem _ _
  rw [heq]; simp

private theorem delta_3 : delta 3 = 2 := by
  rw [delta_eq_card_noOnes]
  let π4 := mkNoOne 4 {4} (by simp) (by simp)
  let π22 := mkNoOne 4 {2, 2} (by simp) (by simp)
  have hne : π4 ≠ π22 := by
    intro h
    have := congrArg (fun x => x.parts.count 4) h
    simp [π4, π22, mkNoOne] at this
  have heq : noOnes 4 = {π4, π22} := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hπ
      rcases (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.2.2.1 π.parts_sum with h | h
      · left; exact Nat.Partition.ext h
      · right; exact Nat.Partition.ext h
    · rintro (rfl | rfl) <;> exact mkNoOne_mem _ _
  rw [heq, Finset.card_pair hne]

private theorem delta_4 : delta 4 = 2 := by
  rw [delta_eq_card_noOnes]
  let π5 := mkNoOne 5 {5} (by simp) (by simp)
  let π32 := mkNoOne 5 {3, 2} (by simp) (by simp)
  have hne : π5 ≠ π32 := by
    intro h
    have := congrArg (fun x => x.parts.count 5) h
    simp [π5, π32, mkNoOne] at this
  have heq : noOnes 5 = {π5, π32} := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hπ
      rcases (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.2.2.2.1 π.parts_sum with h | h
      · left; exact Nat.Partition.ext h
      · right; exact Nat.Partition.ext h
    · rintro (rfl | rfl) <;> exact mkNoOne_mem _ _
  rw [heq, Finset.card_pair hne]

private theorem delta_5 : delta 5 = 4 := by
  rw [delta_eq_card_noOnes]
  let π6 := mkNoOne 6 {6} (by simp) (by simp)
  let π42 := mkNoOne 6 {4, 2} (by simp) (by simp)
  let π33 := mkNoOne 6 {3, 3} (by simp) (by simp)
  let π222 := mkNoOne 6 {2, 2, 2} (by simp) (by simp)
  have heq : noOnes 6 = {π6, π42, π33, π222} := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hπ
      rcases (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.2.2.2.2.1 π.parts_sum with
        h | h | h | h
      · left; exact Nat.Partition.ext h
      · right; left; exact Nat.Partition.ext h
      · right; right; left; exact Nat.Partition.ext h
      · right; right; right; exact Nat.Partition.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact mkNoOne_mem _ _
  rw [heq]
  have h12 : π6 ≠ π42 := fun h => by have := congrArg (fun x => x.parts.count 6) h; simp [π6, π42, mkNoOne] at this
  have h13 : π6 ≠ π33 := fun h => by have := congrArg (fun x => x.parts.count 6) h; simp [π6, π33, mkNoOne] at this
  have h14 : π6 ≠ π222 := fun h => by have := congrArg (fun x => x.parts.count 6) h; simp [π6, π222, mkNoOne] at this
  have h23 : π42 ≠ π33 := fun h => by have := congrArg (fun x => x.parts.count 4) h; simp [π42, π33, mkNoOne] at this
  have h24 : π42 ≠ π222 := fun h => by have := congrArg (fun x => x.parts.count 4) h; simp [π42, π222, mkNoOne] at this
  have h34 : π33 ≠ π222 := fun h => by have := congrArg (fun x => x.parts.count 3) h; simp [π33, π222, mkNoOne] at this
  simp [Finset.card_insert_of_not_mem, h12, h13, h14, h23, h24, h34]

private theorem delta_6 : delta 6 = 4 := by
  rw [delta_eq_card_noOnes]
  let π7 := mkNoOne 7 {7} (by simp) (by simp)
  let π52 := mkNoOne 7 {5, 2} (by simp) (by simp)
  let π43 := mkNoOne 7 {4, 3} (by simp) (by simp)
  let π322 := mkNoOne 7 {3, 2, 2} (by simp) (by simp)
  have heq : noOnes 7 = {π7, π52, π43, π322} := by
    ext π
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hπ
      rcases (classify_ge_two π.parts (fun _ hi => parts_ge_two hπ hi)).2.2.2.2.2.2 π.parts_sum with
        h | h | h | h
      · left; exact Nat.Partition.ext h
      · right; left; exact Nat.Partition.ext h
      · right; right; left; exact Nat.Partition.ext h
      · right; right; right; exact Nat.Partition.ext h
    · rintro (rfl | rfl | rfl | rfl) <;> exact mkNoOne_mem _ _
  rw [heq]
  have h12 : π7 ≠ π52 := fun h => by have := congrArg (fun x => x.parts.count 7) h; simp [π7, π52, mkNoOne] at this
  have h13 : π7 ≠ π43 := fun h => by have := congrArg (fun x => x.parts.count 7) h; simp [π7, π43, mkNoOne] at this
  have h14 : π7 ≠ π322 := fun h => by have := congrArg (fun x => x.parts.count 7) h; simp [π7, π322, mkNoOne] at this
  have h23 : π52 ≠ π43 := fun h => by have := congrArg (fun x => x.parts.count 5) h; simp [π52, π43, mkNoOne] at this
  have h24 : π52 ≠ π322 := fun h => by have := congrArg (fun x => x.parts.count 5) h; simp [π52, π322, mkNoOne] at this
  have h34 : π43 ≠ π322 := fun h => by have := congrArg (fun x => x.parts.count 4) h; simp [π43, π322, mkNoOne] at this
  simp [Finset.card_insert_of_not_mem, h12, h13, h14, h23, h24, h34]

/-- If `delta (m - 1) = delta m` (with `m ≥ 1`), then `m` is never attained by `a`. -/
private theorem not_mem_range_of_eq {m : ℕ} (hm : 1 ≤ m) (heq : delta (m - 1) = delta m) :
    ∀ n : ℕ, a n ≠ m := by
  intro n han
  have hspec : n ≤ delta (a n) := Nat.find_spec (exists_delta_ge n)
  rw [han, ← heq] at hspec
  have hmin : a n ≤ m - 1 := Nat.find_min' (exists_delta_ge n) hspec
  omega

/-- If `delta (m - 1) < delta m` (with `m ≥ 1`), then `a (delta m) = m`. -/
private theorem a_delta_eq {m : ℕ} (hm : 1 ≤ m) (hlt : delta (m - 1) < delta m) :
    a (delta m) = m := by
  unfold a
  rw [Nat.find_eq_iff]
  refine ⟨le_rfl, ?_⟩
  intro k hk
  have hle : delta k ≤ delta (m - 1) := delta_le_of_le (by omega)
  omega

theorem spezia_conjecture_proof (m : ℕ) :
    (∃ n : ℕ, a n = m) ↔ m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 6 := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact not_mem_range_of_eq (by omega) (by rw [delta_1, delta_2]) n
    · exact not_mem_range_of_eq (by omega) (by rw [delta_3, delta_4]) n
    · exact not_mem_range_of_eq (by omega) (by rw [delta_5, delta_6]) n
  · rintro ⟨h2, h4, h6⟩
    by_cases hm7 : 7 ≤ m
    · refine ⟨delta m, a_delta_eq (by omega) ?_⟩
      have h := delta_strict_mono (k := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at h
    · interval_cases m
      · refine ⟨0, ?_⟩
        unfold a
        rw [Nat.find_eq_iff]
        exact ⟨by omega, fun k hk => by omega⟩
      · exact ⟨delta 1, a_delta_eq (by omega) (by rw [delta_0, delta_1]; omega)⟩
      · exact absurd rfl h2
      · exact ⟨delta 3, a_delta_eq (by omega) (by rw [delta_2, delta_3]; omega)⟩
      · exact absurd rfl h4
      · exact ⟨delta 5, a_delta_eq (by omega) (by rw [delta_4, delta_5]; omega)⟩
      · exact absurd rfl h6

end ConjectureLab.OeisA360635
