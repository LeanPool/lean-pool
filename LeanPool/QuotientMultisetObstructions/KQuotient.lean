/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Card

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! Quotient-realizable multisets, Problem 5.5.
The two enumerations use the index set Fin (Nat.card G). -/

namespace QuotientWords

noncomputable section

/-- Finite carriers are given their canonical enumeration instance locally. -/
local instance instFintypeOfFinite {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

variable {G : Type*} [Group G]

/-- Quotient realizability by two bijective enumerations. -/
def Realizable (A : Multiset G) : Prop :=
  ∃ b c : Fin (Nat.card G) ≃ G,
    Finset.univ.val.map (fun i => b i * (c i)⁻¹) = A

/-- Product-one multiset condition. -/
def ProductOne (A : Multiset G) : Prop :=
  ∃ w : List G, (w : Multiset G) = A ∧ w.prod = 1

theorem permutation_of_realizable [Fintype G] {A : Multiset G} (h : Realizable A) :
    ∃ f : Equiv.Perm G, Finset.univ.val.map (fun i => f i * i⁻¹) = A := by
  obtain ⟨b,c,e⟩ := h
  refine ⟨c.symm.trans b, ?_⟩
  rw [← Multiset.map_univ_val_equiv c, Multiset.map_map]
  simpa [Function.comp_def] using e

/-- Only two exceptional quotients are allowed. They need not be distinct. -/
theorem two_exceptions [Finite G] {g x : G} {n : ℕ} (hne : g * x ≠ x * g) :
    ¬ Realizable (g * x ::ₘ x⁻¹*g ::ₘ Multiset.replicate n g) := by
  classical
  intro h
  obtain ⟨f, hf⟩ := permutation_of_realizable h
  obtain ⟨a, _, ha, ha'⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hf
  obtain ⟨b, _, hb, hb'⟩ := (Multiset.map_eq_cons _ _ _ _).mpr ha'
  have fix (t : G) (hta : t ≠ a) (htb : t ≠ b) : f t = g * t := by
    have ht : t ∈ (Finset.univ.val.erase a).erase b := by
      simp [Multiset.mem_erase_of_ne htb, Multiset.mem_erase_of_ne hta]
    have hq := Multiset.mem_map_of_mem (fun i => f i * i⁻¹) ht
    rw [hb'] at hq
    exact mul_inv_eq_iff_eq_mul.mp (Multiset.eq_of_mem_replicate hq)
  have range (s : G) : f s = g * s ∨ f s = g * a ∨ f s = g * b := by
    obtain ⟨t, ht⟩ := (Equiv.mulLeft g).surjective (f s)
    change g * t = f s at ht
    by_cases hta : t = a
    · exact Or.inr (Or.inl (hta ▸ ht.symm))
    by_cases htb : t = b
    · exact Or.inr (Or.inr (htb ▸ ht.symm))
    have eq := f.injective ((fix t hta htb).trans ht)
    exact Or.inl (eq ▸ ht.symm)
  have hx : x ≠ 1 := by
    rintro rfl
    simp at hne
  have ha1 := mul_inv_eq_iff_eq_mul.mp ha
  have hb1 := mul_inv_eq_iff_eq_mul.mp hb
  have na : f a ≠ g * a := by
    intro e
    exact hx (mul_left_cancel ((mul_right_cancel (ha1.symm.trans e)).trans (mul_one g).symm))
  have nb : f b ≠ g * b := by
    intro e
    have ex : x⁻¹ = 1 :=
      mul_right_cancel ((mul_right_cancel (hb1.symm.trans e)).trans (one_mul g).symm)
    exact hx (inv_eq_one.mp ex)
  have ea := ((range a).resolve_left na).resolve_left na
  have eb := ((range b).resolve_left nb).resolve_right nb
  have ba : x * a = b := mul_left_cancel ((mul_assoc g x a).symm.trans (ha1.symm.trans ea))
  apply hne
  apply mul_right_cancel (b := a)
  rw [mul_assoc, ba, mul_assoc, ← eb, hb1, mul_assoc, mul_inv_cancel_left]

theorem problem5_5 [Finite G] (hn : ∃ g x : G, g * x ≠ x * g) :
    ∃ A : Multiset G, A.card = Nat.card G ∧ ProductOne A ∧ ¬ Realizable A := by
  let := Fintype.ofFinite G
  obtain ⟨g,x,hne⟩ := hn
  have h2 : 1 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨g * x,x * g,hne⟩
  let n := Nat.card G - 2
  have hn' : 2 + n = Nat.card G := Nat.add_sub_of_le h2
  refine ⟨g * x ::ₘ x⁻¹*g ::ₘ Multiset.replicate n g, ?_, ?_, two_exceptions hne⟩
  · simp only [Multiset.card_cons, Multiset.card_replicate]
    omega
  · refine ⟨g * x :: x⁻¹*g :: List.replicate n g, ?_, ?_⟩
    · rw [← Multiset.coe_replicate]
      rfl
    · rw [List.prod_cons, List.prod_cons, List.prod_replicate, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel_right, ← pow_two, ← pow_add, hn', pow_card_eq_one']

end
end QuotientWords

