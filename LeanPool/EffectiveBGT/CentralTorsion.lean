/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RankJoint

/-! Intersect the actual torsion and the inverse image of the
centre. Outside this intersection the two generator bounds add. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Subgroup

variable {V : Type} [Group V] {I J : Subgroup V} [I.Normal] [J.Normal] {r d : ℕ}

open Classical in
theorem central_torsion (le : I ≤ J) (fin : Finite J)
    (a : RankLE (⊤ : Subgroup ((V ⧸ I) ⧸ center (V ⧸ I))) r)
    (b : RankLE (⊤ : Subgroup (V ⧸ J)) d) :
    ∃ (L : Subgroup V) (_ : L.Normal), I ≤ L ∧ L ≤ J ∧ Finite L ∧
      (∀ x, x ∈ L ↔ x ∈ J ∧ QuotientGroup.mk' I x ∈ center (V ⧸ I)) ∧
      RankLE (⊤ : Subgroup (V ⧸ L)) (r + d) := by
  let f := QuotientGroup.mk' I
  let g := QuotientGroup.mk' J
  let v := QuotientGroup.mk' (center (V ⧸ I))
  let L := J ⊓ (center (V ⧸ I)).comap f
  have sm : L ≤ J := inf_le_left
  have incl : I ≤ L := by
    intro x hx
    refine ⟨le hx, mem_comap.mpr ?_⟩
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact one_mem _
  have small := Finite.of_injective (Subgroup.inclusion sm) (Subgroup.inclusion_injective sm)
  refine ⟨L, inferInstance, incl, sm, small, fun _ => Iff.rfl,?_⟩
  apply a.pair b (v.comp f) g (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective _)
  intro x e h
  exact (QuotientGroup.eq_one_iff x).mpr
    ⟨(QuotientGroup.eq_one_iff x).mp h, (QuotientGroup.eq_one_iff (f x)).mp e⟩

end BGT.Layers
