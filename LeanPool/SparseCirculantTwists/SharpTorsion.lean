/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpGenerators
public import Mathlib.Data.Finset.Powerset

/-! A group-theoretic obstruction to equality in the degree bound. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Number of elements killed by multiplication by n. -/
def killed (G : Type) [AddCommGroup G] [DecidableEq G] [Fintype G] (n : ℕ) :=
  Fintype.card {x : G // n • x = 0}

private theorem count_fiber {P : Type} [Fintype P] (n : ℕ) (f : G × P → G)
    (h : ∀ a b, f a = f b → n • (a.1 - b.1) = 0)
    (hu : ∀ a b, f a = f b → a.1 = b.1 → a = b) :
    Fintype.card P ≤ killed G n := by
  classical
  by_contra! he
  have hc : Fintype.card G * killed G n < Fintype.card (G × P) := by
    rw [Fintype.card_prod]
    exact Nat.mul_lt_mul_of_pos_left he Fintype.card_pos
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hc
  let F := Finset.univ.filter (fun a => f a = y)
  have ht : killed G n < F.card := hy
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) ht)
  have hv (b : G × P) (hb : b ∈ F) : f b = y := (Finset.mem_filter.mp hb).2
  let φ : ↥F → {x : G // n • x = 0} :=
    fun b => ⟨b.val.1 - a.1, h b a ((hv b b.property).trans (hv a ha).symm)⟩
  have hinj : Function.Injective φ := by
    intro b c e
    apply Subtype.ext
    exact hu b c ((hv b b.property).trans (hv c c.property).symm)
      (sub_left_inj.mp (congrArg Subtype.val e))
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe] at hle
  exact not_le_of_gt ht hle

variable {J B : Finset G}

omit [DecidableEq G] in
private theorem independent_bits
    (h : ∀ i ∈ B, ∃ χ : G →+ ZMod (Fintype.card G),
      χ i ≠ 0 ∧ ∀ b ∈ B, b ≠ i → χ b = 0)
    {U V : Finset G} (hU : U ⊆ B) (hV : V ⊆ B)
    (he : (∑ b ∈ U, b) = ∑ b ∈ V, b) : U ⊆ V := by
  intro i hi
  by_contra hv
  obtain ⟨χ, hn, hz⟩ := h i (hU hi)
  have e := congrArg χ he
  rw [map_sum, map_sum, Finset.sum_eq_single i] at e
  · apply hn
    rw [e]
    exact Finset.sum_eq_zero (fun b hb => hz b (hV hb) (fun he => hv (he ▸ hb)))
  · exact fun b hb hne => hz b (hU hb) hne
  · exact fun h' => (h' hi).elim

/-- The independent ordinary jumps already force this much 2-torsion. -/
theorem killed_two (hc : (cayley (J ∪ B)).Connected)
    {N : ℕ} (hs : Fintype.card G = 2 ^ N)
    (hi : ∀ i ∈ J, ¬(cayley (J.erase i ∪ B)).Connected) :
    2 ^ J.card ≤ killed G 2 := by
  let f (z : G × ↥J.powerset) := z.1 + z.1 + ∑ a ∈ z.2.val, a
  have he (a b : G × ↥J.powerset) (h : f a = f b) : a.2 = b.2 := by
    apply Subtype.ext
    exact independent_mod_two hc hs hi (Finset.mem_powerset.mp a.2.property)
      (Finset.mem_powerset.mp b.2.property) (Finset.empty_subset B) (Finset.empty_subset B)
      (x := a.1) (y := b.1) (by simpa only [Finset.sum_empty, add_zero] using h)
  rw [← Finset.card_powerset, ← Fintype.card_coe]
  apply count_fiber 2 f
  · intro a b h
    have e := he a b h
    unfold f at h
    rw [e] at h
    rw [smul_sub, two_nsmul, two_nsmul, add_right_cancel h, sub_self]
  · exact fun a b h h' => Prod.ext h' (he a b h)

omit [DecidableEq G] [Fintype G] in
private theorem bits_two (hB : ∀ b ∈ B, -b = b) {U : Finset G} (hU : U ⊆ B) :
    (2 : ℕ) • (∑ b ∈ U, b) = 0 := by
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [two_nsmul]
  exact (congrArg (· + b) (hB b (hU hb)).symm).trans (neg_add_cancel b)

/-- Including the involution choices forces a stronger 4-torsion bound. -/
theorem killed_four (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ)
    (hs : Fintype.card G = 4 ^ J.card * 2 ^ B.card) :
    2 ^ J.card * 2 ^ B.card ≤ killed G 4 := by
  have hpow : Fintype.card G = 2 ^ (2 * J.card + B.card) := by
    rw [hs, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  have hi := pair_indispensable hB hc hn hs
  have hb := separate_bit hB hc hn hs
  let P := ↥J.powerset × ↥B.powerset
  let f (z : G × P) := z.1 + z.1 + (∑ a ∈ z.2.1.val, a) + (∑ b ∈ z.2.2.val, b)
  have he (a b : G × P) (h : f a = f b) : a.2.1 = b.2.1 := by
    apply Subtype.ext
    exact independent_mod_two hc hpow hi (Finset.mem_powerset.mp a.2.1.property)
      (Finset.mem_powerset.mp b.2.1.property) (Finset.mem_powerset.mp a.2.2.property)
      (Finset.mem_powerset.mp b.2.2.property) (x := a.1) (y := b.1) h
  rw [← Finset.card_powerset, ← Finset.card_powerset, ← Fintype.card_coe,
    ← Fintype.card_coe, ← Fintype.card_prod]
  apply count_fiber 4 f
  · intro a b h
    have e := he a b h
    unfold f at h
    rw [e] at h
    have h2 := congrArg (fun x : G => (2 : ℕ) • x) h
    simp only [smul_add, bits_two hB (Finset.mem_powerset.mp a.2.2.property),
      bits_two hB (Finset.mem_powerset.mp b.2.2.property), add_zero] at h2
    have hc' := add_right_cancel h2
    rw [smul_sub, show (4 : ℕ) = 2 + 2 from rfl, add_smul, add_smul, hc', sub_self]
  · intro a b h h'
    have e := he a b h
    unfold f at h
    rw [e, h'] at h
    have h₁ := Finset.mem_powerset.mp a.2.2.property
    have h₂ := Finset.mem_powerset.mp b.2.2.property
    exact Prod.ext h' (Prod.ext e (Subtype.ext
      (Finset.Subset.antisymm (independent_bits hb h₁ h₂ (add_left_cancel h))
        (independent_bits hb h₂ h₁ (add_left_cancel h.symm)))))

/-- At exact degree equality an abelian group must have at least as many
pairs of 2- and 4 - torsion elements as there are elements of the group. -/
theorem torsion_necessary (hB : ∀ b ∈ B, -b = b) (hc : (cayley (J ∪ B)).Connected)
    (hn : ∀ χ : G →+ ZMod (Fintype.card G), χ ≠ 0 → ¬CharStable (J ∪ B) χ)
    (hs : Fintype.card G = 4 ^ J.card * 2 ^ B.card) :
    Fintype.card G ≤ killed G 2 * killed G 4 := by
  have hpow : Fintype.card G = 2 ^ (2 * J.card + B.card) := by
    rw [hs, pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  calc
    _ = 2 ^ J.card * (2 ^ J.card * 2 ^ B.card) := by
      rw [hpow, two_mul, pow_add, pow_add, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (killed_two hc hpow (pair_indispensable hB hc hn hs))
       (killed_four hB hc hn hs)

end Twist.Sharp
