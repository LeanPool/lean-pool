/-
Copyright (c) 2026 Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
module

public import Mathlib.GroupTheory.Nilpotent

/-! Lean Pool module documentation for quotient multiset obstructions. -/
@[expose] public section

/-! The finite-group dichotomy for the two-valued product-one problem.
If all pairs of coprime orders commute, every Sylow normalizer contains
a Sylow subgroup for each prime, so each such normalizer is the group. -/

namespace QuotientWords
open Subgroup
variable {G : Type*} [Group G] [Finite G]

theorem nilpotent_of_coprime_commute
    (h : ∀ x y : G, Nat.Coprime (orderOf x) (orderOf y) → Commute x y) :
    Group.IsNilpotent G := by
  apply (Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr
  intro p hp P
  rw [← normalizer_eq_top_iff, ← index_eq_one]
  by_contra hn
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
  have hne : p ≠ q := by
    rintro rfl
    exact P.not_dvd_index (hd.trans (index_dvd_of_le le_normalizer))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have hcop :=
    IsPGroup.coprime_card_of_ne p q hne (P : Subgroup G) (Q : Subgroup G)
      P.isPGroup Q.isPGroup
  have hc : (Q : Subgroup G) ≤ centralizer (P : Set G) := by
    intro y hy
    apply mem_centralizer_iff.mpr
    intro x hx
    exact h x y (Nat.Coprime.of_dvd ((P : Subgroup G).orderOf_dvd_natCard hx)
      ((Q : Subgroup G).orderOf_dvd_natCard hy) hcop)
  exact Q.not_dvd_index (hd.trans (index_dvd_of_le (hc.trans (centralizer_le_normalizer _))))

theorem two_dichotomy :
    (∃ x y : G, ¬ Commute x y ∧ Nat.Coprime (orderOf x) (orderOf y)) ∨
    (∀ H : Subgroup G, H ≠ ⊤ → ∃ N : Subgroup G, N.Normal ∧ H ≤ N ∧ N ≠ ⊤) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have : Group.IsNilpotent G :=
    nilpotent_of_coprime_commute fun x y hc => by
      by_contra h
      exact hn ⟨x,y,h,hc⟩
  intro H hH
  obtain ⟨N,hN,hle⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  exact ⟨N,Group.normalizerCondition_of_isNilpotent.normal_of_coatom N hN,hle,hN.ne_top⟩

end QuotientWords
