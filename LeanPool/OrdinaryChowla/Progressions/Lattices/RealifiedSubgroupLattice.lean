/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.PetalComparisonTree

/-! # Realified Subgroup Lattice -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

/-- BCH homomorphism from the realification of `K` to its subgroup in the ambient
realification. -/
noncomputable def realificationSubgroupHom (K : LieSubalgebra ℚ L) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] K) s
      (realification_lowerCentralSeries_eq_bot (lie_subalgebra_lowerCentralSeries_eq_bot hnil K)) →*
      realificationSubgroup (hnil := hnil) K :=
  (realificationMap (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)
    (hM := hnil) K.incl).codRestrict _ (realificationMap_incl_mem (hnil := hnil) K)

theorem realificationSubgroupHom_injective (K : LieSubalgebra ℚ L) :
    Function.Injective (realificationSubgroupHom (hnil := hnil) K) := by
  intro x y hxy
  exact realificationMap_incl_injective K (congrArg Subtype.val hxy)

theorem realificationSubgroupHom_surjective (K : LieSubalgebra ℚ L) :
    Function.Surjective (realificationSubgroupHom (hnil := hnil) K) := by
  intro g
  have hg : g.val ∈ (realificationMap
      (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl).range := by
    rw [realificationMap_incl_range]
    exact g.property
  obtain ⟨x, hx⟩ := hg
  exact ⟨x, Subtype.ext hx⟩

theorem realificationSubgroupHom_lattice_comap (K : LieSubalgebra ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) :
    ((Γ.map realificationHom).comap (realificationSubgroup (hnil := hnil) K).subtype).comap
      (realificationSubgroupHom (hnil := hnil) K) =
      (Γ.comap (map (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) K.incl)).map
        (realificationHom (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K)) :=
  realification_subgroup_comap_incl K Γ

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem continuous_realificationSubgroupHom (K : LieSubalgebra ℚ L)
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)] [FiniteDimensional ℚ K] :
    Continuous (realificationSubgroupHom (hnil := hnil) K) := by
  have hlinear : Continuous (realificationLieHom K.incl) :=
    (realificationLieHom K.incl).toLinearMap.continuous_of_finiteDimensional
  have hgroup : Continuous (realificationMap
      (hnil := lie_subalgebra_lowerCentralSeries_eq_bot hnil K) (hM := hnil) K.incl) :=
    continuous_map_of_continuous (realLieHomToRat (realificationLieHom K.incl)) hlinear
  exact hgroup.subtype_mk _

end Erdos3.NilpotentLieBCHGroup

end

end OAI
