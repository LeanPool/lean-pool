/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Blow.Scale
public import LeanPool.LiYau.Weight.Operator

/-! # Uniform control of rescaled filtration-preserving operators -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Horizontal
noncomputable section
namespace Blow
open LiYau.Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L R : E →L[ℝ] E →L[ℝ] E} {t r s : ℝ} {N : ℕ}
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
local notation "U" => layers L N
variable (W : Weights (layers L N))

theorem scale_preserve {A : E →L[ℝ] E} (a : ∀ n, Preserves A (tower L n)) (p : r ≠ 0) :
    A * scale W r = scale W r * W.rescale A 0 r := by
  have b : Weights.Raises (layers L N) A 0 := fun n => a (N-n)
  rw [W.rescale_eq b p,pow_zero,one_smul]
  ext v
  change A (scale W r v) = scale W r (W.scale r⁻¹ (A (W.scale r v)))
  rw [scale_apply,scale_apply,W.cancel p,map_smul]

theorem uniform (B : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r ∈ Set.Icc (0:ℝ) 1,
    ∀ A : E →L[ℝ] E, ‖A‖ ≤ B → ‖W.rescale A 0 r‖ ≤ K := by
  let : ProperSpace (Op) := FiniteDimensional.proper ℝ (Op)
  let f := fun z : ℝ × (Op) => W.rescale z.2 0 z.1
  have h : Continuous f := by
    unfold f Weights.rescale
    apply continuous_finsetSum
    intro i _
    have c := W.normalized_continuous (W.level i + 0)
    fun_prop
  obtain ⟨K,k⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_closedBall (0:Op) B)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max 1 K,le_max_left _ _,fun r p A q => (k (r,A) ⟨p,mem_closedBall.mpr
    (by simpa using q)⟩).trans (le_max_right _ _)⟩

end Blow
end
end LiYau.Horizontal
