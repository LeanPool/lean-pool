/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeDigits

/-! Integer characters detect infinite abelian quotients. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup
open scoped commutatorElement
open scoped Pointwise

variable {G : Type} [Group G] {K H D A : Subgroup G}

open Classical in
theorem finite_if_no_char (X : Type) [Group X] [Group.FG X] (der : commutator X ≤ ⊥)
    (none : ∀ f : Characters X, f = 0) : Finite X := by
  obtain ⟨F, test⟩ := Characters.finite_invisible X
  have inside (x : X) : Group.Abelianization.of x ∈ F :=
    test x (fun f => by rw [none f]; rfl)
  let t (x : X) : ↥F := ⟨Group.Abelianization.of x, inside x⟩
  apply Finite.of_injective t
  intro x y he
  have a : Group.Abelianization.of x = Group.Abelianization.of y := congrArg Subtype.val he
  have z : x * y⁻¹ ∈ commutator X := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, a, mul_inv_cancel]
  exact mul_inv_eq_one.mp (show x * y⁻¹ = 1 from der z)

open Classical in
theorem Enough.covers [Group.FG H] (e : Enough H K) (sub : K ≤ H)
    (der : ⁅H, H⁆ ≤ K) : Covers K H := by
  let N := K.subgroupOf H
  have : N.Normal := (normal_subgroupOf_iff_le_normalizer sub).mpr (fun _ hx =>
    normalizes_of_comm sub der hx)
  let π := QuotientGroup.mk' N
  have d : commutator H ≤ N := by
    apply lift_map_le H.subtype_injective
    rwa [map_subtype_commutator, map_subgroupOf_eq_of_le sub]
  have z : commutator (H ⧸ N) ≤ ⊥ := by
    have eq : (commutator H).map π = ⊥ := by
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [commutator_def, map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), ← commutator_def] at eq
    exact eq.le
  have none (f : Characters (H ⧸ N)) : f = 0 := by
    let a : Characters H := f.comp (MonoidHom.toAdditive π)
    have b : a = 0 := by
      apply e
      intro x hx
      rw [read_def _ (sub hx)]
      have q : π ⟨x, sub hx⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      change Characters.val f (π ⟨x, sub hx⟩) = 0
      rw [q, Characters.one]
    apply Characters.ext
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact (congrArg (fun c => Characters.val c y) b : Characters.val a y = 0)
  have fi := finite_if_no_char _ z none
  have m := of_index (finiteIndex_iff_finite_quotient.mpr fi : N.FiniteIndex)
  rwa [map_subgroupOf_eq_of_le sub] at m

open Classical in
theorem read_zero_sup (f : Characters H) (k : K ≤ H) (d : D ≤ H)
    (a : ∀ x ∈ K, read f x = 0) (b : ∀ x ∈ D, read f x = 0) :
    ∀ x ∈ K ⊔ D, read f x = 0 := by
  let t : H →* Multiplicative ℤ := AddMonoidHom.toMultiplicative f
  have sub : K ⊔ D ≤ t.ker.map H.subtype := by
    apply sup_le
    · exact fun _ hx => ⟨⟨_, k hx⟩, (read_def f (k hx)).symm.trans (a _ hx), rfl⟩
    exact fun _ hx => ⟨⟨_, d hx⟩, (read_def f (d hx)).symm.trans (b _ hx), rfl⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := sub hx
  exact (read_def f z.property).trans hz

open Classical in
theorem read_zero_bracket {U : Subgroup G} (f : Characters U) (le : ⁅A, H⁆ ≤ U)
    (z : ∀ x ∈ A, ∀ y ∈ H, read f ⁅x, y⁆ = 0) :
    ∀ t ∈ ⁅A, H⁆, read f t = 0 := by
  let a : U →* Multiplicative ℤ := AddMonoidHom.toMultiplicative f
  have t : ⁅A, H⁆ ≤ a.ker.map U.subtype := by
    apply commutator_le.mpr
    intro x hx y hy
    have b := le (commutator_mem_commutator hx hy)
    exact ⟨⟨_, b⟩, (read_def f b).symm.trans (z _ hx _ hy), rfl⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := t hx
  exact (read_def f v.property).trans hv

end BGT.Gap
