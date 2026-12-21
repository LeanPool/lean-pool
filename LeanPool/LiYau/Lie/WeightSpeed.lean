/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightBounds

/-! # A speed bound for arbitrary subunit controls in rescaled coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable {W : Weights (adLayer V)}
local notation "Op" => E →L[ℝ] E
variable {F G : ℝ → E → X} {J M K L : ℝ × E → E →L[ℝ] E} {A B : E →L[ℝ] E}
variable {P : E → X} {Q : X → E}
local notation "φ" => extChartAt I (1:X)
variable {ρ : ℝ} {N : Set X}

omit [I.Boundaryless] [LieGroup I ∞ X]

/-- A uniform speed bound from the sum of the generating-vector norms. -/
def speedBound (V : ι → GroupLieAlgebra I X) := 1 + 2 * ∑ i, ‖T (V i)‖

omit [FiniteDimensional ℝ E] in
theorem speed_pos (V : ι → GroupLieAlgebra I X) : 0 < speedBound V := by
  unfold speedBound
  positivity

theorem control_norm (W : Weights (adLayer V)) (k : ∑ i, a i ^ 2 ≤ 1) (p : 0 < r)
    (L : E →L[ℝ] E) (b : ‖L‖ ≤ 2) :
    ‖L (W.scale r⁻¹ (T (∑ i, a i • V i)))‖ ≤ speedBound V/r := by
  let v := T (∑ i, a i • V i)
  have m : v ∈ U 0 := by
    unfold v
    rw [map_sum]
    apply Submodule.sum_mem _
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (layer_basic V i)
  have j : ‖v‖ ≤ ∑ i, ‖T (V i)‖ := by
    unfold v
    rw [map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have u := (Finset.single_le_sum (f:=fun i => (a i)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans k
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [sq_abs (a i)])
  rw [W.scale_basic m,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr p).le
  unfold speedBound
  exact (L.le_opNorm _).trans ((mul_le_mul b j (norm_nonneg _) (by norm_num)).trans
    (le_add_of_nonneg_left one_pos.le))

theorem velocity_pull (W : Weights (adLayer V)) (j : Velocity V γ t a)
    (d : MDifferentiableAt I 𝓘(ℝ, E) Q (γ t)) (p : 0 < r) :
    HasDerivAt (fun s => W.scale r⁻¹ (Q (γ s)))
      (pull W Q r (γ t) (W.scale r⁻¹ (T (∑ i, a i • V i)))) t := by
  rw [pull_apply,W.cancel p.ne',ContinuousLinearEquiv.symm_apply_apply]
  have b := VectorForm.hasDerivAt_comp_of_hasMFDerivAt j d
  exact (W.scale r⁻¹).hasFDerivAt.comp_hasDerivAt t b

end Weighted
end Horizontal
end
end LiYau
