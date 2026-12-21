/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Reverse

/-! # The differential of a dilation on horizontal velocities -/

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


variable {T : X ≃* X} {b : ℝ}

omit [Fintype ι] in
theorem Scales.tangent (h : Scales V T b) (m : CMDiff ∞ T) (i : ι) (x : X) :
    mfderiv I I T x (mulInvariantVectorField (V i) x) =
      b • mulInvariantVectorField (V i) (T x) := by
  have e : T ∘ (x * ·) = (T x * ·) ∘ T := by ext; simp
  have k (z : X) (w : X) : MDifferentiableAt I I (z * ·) w :=
    (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)
  have j := mfderiv_comp_apply_of_eq (1:X) ((m x).mdifferentiableAt (by simp))
    (k x 1) (mul_one x) (V i)
  have q := mfderiv_comp_apply_of_eq (1:X) (k (T x) 1) ((m 1).mdifferentiableAt (by simp))
    (map_one T) (V i)
  rw [e] at j
  refine j.symm.trans (q.trans ?_)
  have translated (z : X) (hz : z = 1) :
      mfderiv I I (T x * ·) 1 (b • mulInvariantVectorField (V i) z) =
        b • mulInvariantVectorField (V i) (T x) := by
    subst z
    rw [map_smul]
    unfold mulInvariantVectorField
    rw [show (fun y : X => 1 * y) = id by ext; simp, mfderiv_id]
    rfl
  rw [h i]
  exact translated (T 1) (map_one T)

theorem Scales.sum (h : Scales V T b) (m : CMDiff ∞ T) (a : ι → ℝ) (x : X) :
    mfderiv I I T x (mulInvariantVectorField (∑ i, a i • V i) x) =
      b • mulInvariantVectorField (∑ i, a i • V i) (T x) := by
  let derivative := mfderiv I I T x
  let before (i : ι) : TangentSpace I x := mulInvariantVectorField (V i) x
  let after (i : ι) : TangentSpace I (T x) := mulInvariantVectorField (V i) (T x)
  have expand (y : X) : mulInvariantVectorField (∑ i, a i • V i) y =
      ∑ i, a i • mulInvariantVectorField (V i) y := by
    simp only [mulInvariantVectorField, map_sum, map_smul]
    rfl
  rw [expand, expand]
  change derivative (∑ i, a i • before i) = b • ∑ i, a i • after i
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    derivative (a i • before i) = a i • derivative (before i) := map_smul _ _ _
    _ = a i • (b • after i) := congrArg ((a i) • ·) (h.tangent m i x)
    _ = b • (a i • after i) := smul_comm (a i) b (after i)

end Horizontal
end
end LiYau
