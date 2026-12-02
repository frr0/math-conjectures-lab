import Mathlib
import ConjectureLab.OeisA133907.Defs

namespace ConjectureLab.OeisA133907

/-- Lucas: `(n+p).choose p % p = 1 ↔ p ∣ n / p`. -/
lemma choose_add_prime_mod_eq_one_iff (p n : ℕ) (hp : p.Prime) :
    (n + p).choose p % p = 1 ↔ p ∣ n / p := by
  haveI := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n + p) (k := p) (p := p)
  have h1 : (n + p) / p = n / p + 1 := by
    rw [Nat.add_div_right _ hp.pos]
  have h2 : (n + p) % p = n % p := by simp
  rw [h1, h2, Nat.mod_self, Nat.div_self hp.pos] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, one_mul] at h
  have h3 : (n + p).choose p % p = (n / p + 1) % p := h
  rw [h3]
  have hp1 : 1 < p := hp.one_lt
  constructor
  · intro h4
    have : (n / p + 1) % p = 1 % p := by rw [h4, Nat.mod_eq_of_lt hp1]
    have := (Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.ModEq] using this : n / p + 1 ≡ 0 + 1 [MOD p]))
    exact (Nat.modEq_zero_iff_dvd).1 this
  · intro h4
    have : n / p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 h4
    have := this.add_right 1
    rw [Nat.ModEq] at this
    rw [this]; simp [Nat.mod_eq_of_lt hp1]

/-- Fermat power sum in `ZMod p`: `S(n) + n/p = n`. -/
lemma powsum_add_div_cast (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (((∑ k in Finset.Icc 1 n, k ^ (p - 1) : ℕ) : ZMod p) + ((n / p : ℕ) : ZMod p)) = (n : ZMod p) := by
  haveI := Fact.mk hp
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.succ_div]
    push_cast
    have key : ((m + 1 : ℕ) : ZMod p) ^ (p - 1) = if p ∣ m + 1 then 0 else 1 := by
      split_ifs with hd
      · have : ((m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hd
        rw [this, zero_pow (by have := hp.one_lt; omega)]
      · have : ((m + 1 : ℕ) : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 h)
        exact ZMod.pow_card_sub_one_eq_one this
    push_cast at key
    rw [key]
    push_cast at ih
    split_ifs <;> linear_combination ih

lemma powsum_mod_iff (p n : ℕ) (hp : p.Prime) :
    (∑ k in Finset.Icc 1 n, k ^ (p - 1)) % p = n % p ↔ p ∣ n / p := by
  haveI := Fact.mk hp
  have h := powsum_add_div_cast p hp n
  rw [← ZMod.natCast_eq_natCast_iff', ← (ZMod.natCast_zmod_eq_zero_iff_dvd (n / p) p)]
  constructor
  · intro h1; rw [h1] at h; simpa using h
  · intro h1; rw [h1] at h; simpa using h

lemma set_eq (n : ℕ) :
    {p : ℕ | p.Prime ∧ (n + p).choose p % p = 1} =
    {p : ℕ | p.Prime ∧ (∑ k in Finset.Icc 1 n, k ^ (p - 1)) % p = n % p} := by
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, (powsum_mod_iff p n hp).2 ((choose_add_prime_mod_eq_one_iff p n hp).1 h)⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, (choose_add_prime_mod_eq_one_iff p n hp).2 ((powsum_mod_iff p n hp).1 h)⟩

theorem conjecture_proof (n : ℕ) (_hn : 1 ≤ n) : a n = b n ∧ A317358 n ≤ a n := by
  have hab : a n = b n := by unfold a b; rw [set_eq]
  refine ⟨hab, ?_⟩
  rw [hab]
  unfold b A317358
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have hne : {p : ℕ | p.Prime ∧ (∑ k in Finset.Icc 1 n, k ^ (p - 1)) % p = n % p}.Nonempty := by
    refine ⟨p, hp, (powsum_mod_iff p n hp).2 ?_⟩
    rw [Nat.div_eq_of_lt (by omega)]; exact dvd_zero p
  have hmem := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨hmem.1.one_lt, hmem.2⟩

end ConjectureLab.OeisA133907
