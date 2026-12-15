/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RankSet

/-! Separate the kernel in the fourth power from the finite normal
subgroup of all torsion. Only the latter costs generator rank. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {W : Type} [Group W] {S : Finset W} {I : Subgroup W} [I.Normal] {r : ℕ}

open Classical in
theorem finite_order (J : Subgroup W) [Finite J] {x : W} (hx : x ∈ J) : IsOfFinOrder x := by
  obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hx⟩ : J))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, p, congrArg Subtype.val e⟩

open Classical in
theorem finite_factor (fi : Finite I)
    (a : Alphabet (S.image (QuotientGroup.mk' I)) r) :
    ∃ (J : Subgroup W) (_ : J.Normal), I ≤ J ∧ Finite J ∧
      (∀ x, x ∈ J ↔ IsOfFinOrder x) ∧ Aperiodic (W ⧸ J) ∧ Group.IsNilpotent (W ⧸ J) := by
  let f := QuotientGroup.mk' I
  let U := finiteCore (W ⧸ I)
  let J := U.comap f
  have sm : Finite f.ker := by rw [QuotientGroup.ker_mk']; exact fi
  have : Finite J := finite_pull f (QuotientGroup.mk'_surjective _) sm U a.core
  have le : I ≤ J := by
    intro x hx
    apply mem_comap.mpr
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _
  have incl (x : W) (hx : IsOfFinOrder x) : x ∈ J := by
    obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    apply mem_comap.mpr
    exact (a.no_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, p, by rw [← map_pow, e, map_one]⟩)
  refine ⟨J, inferInstance, le, inferInstance, fun x => ⟨fun hx => finite_order J hx, incl x⟩,?_,?_⟩
  · apply Isolated.quotient
    intro x n pn e
    exact incl _ ((finite_order J e).of_pow pn.ne')
  let : Group.IsNilpotent (W ⧸ I) := ⟨r, a.top⟩
  let p := QuotientGroup.mk' J
  let v : W ⧸ I →* W ⧸ J := QuotientGroup.lift I p
    (le.trans (QuotientGroup.ker_mk' J).ge)
  apply Group.nilpotent_of_surjective v
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨f y, rfl⟩

end BGT.Layers
