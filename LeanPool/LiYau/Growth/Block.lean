/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.Growth.Flag

/-! # Uniform bounds on the action induced on a successive quotient -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Growth
variable {X E : Type*} [Group X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable (A : X →* (E →L[ℝ] E)) (n : ℕ)

theorem block_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ∀ v ∈ flag A (n+1),
      ‖(flag A n).mkQ (A x v)‖ ≤ B * ‖(flag A n).mkQ v‖ := by
  let U := flag A n
  let W := flag A (n+1)
  let Y := W.map U.mkQ
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let g (x : X) := ((U.mapQ U (A x).toLinearMap
    (show U ≤ U.comap (A x).toLinearMap from
      fun _ => flag_stable A n x _)).toContinuousLinearMap).comp
      Y.subtypeL
  have b (v : Y) : ∃ C : ℝ, ∀ x, ‖g x v‖ ≤ C := by
    obtain ⟨w,h,e⟩ := v.property
    obtain ⟨C,c⟩ := flag_bound A n h
    refine ⟨C,fun x => ?_⟩
    unfold g
    rw [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,← e]
    exact c x
  obtain ⟨C,c⟩ := banach_steinhaus b
  refine ⟨C,(norm_nonneg _).trans (c 1),fun x v hv => ?_⟩
  let y : Y := ⟨U.mkQ v,⟨v,hv,rfl⟩⟩
  exact ((g x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (c x) (norm_nonneg _))

theorem block_operator {D : E →L[ℝ] E} (h : ∀ w ∈ flag A n, D w ∈ flag A n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖(flag A n).mkQ (D v)‖ ≤ B * ‖(flag A n).mkQ v‖ := by
  let U := flag A n
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let L := (U.mapQ U D.toLinearMap (show U ≤ U.comap D.toLinearMap from h)).toContinuousLinearMap
  exact ⟨‖L‖,norm_nonneg L,fun v => L.le_opNorm (U.mkQ v)⟩

end Growth
end
end LiYau
