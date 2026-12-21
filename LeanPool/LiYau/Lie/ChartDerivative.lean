/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Differential
public import LeanPool.LiYau.Smooth.Integral

/-! # Chart expression for left-invariant derivatives at an arbitrary point -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [μ.Regular]
open scoped Pointwise
namespace Horizontal

omit [IsTopologicalGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E] in
theorem chart (v : GroupLieAlgebra I X) (c : CMDiff ∞ f) (y : X) :
    let e := extChartAt I (1:X)
    horizontal v f y =
      fderiv ℝ (fun z => f (y*e.symm z)) (e 1) (mvfderiv I e 1 v) := by
  intro e
  let F := fun z => f (y*e.symm z)
  have k : ContMDiffAt I 𝓘(ℝ,E) ∞ e 1 := contMDiffAt_extChartAt
  have l : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (1:X)).contMDiffAt (extChartAt_target_mem_nhds _)
  have i : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F (e 1) :=
    (c _).comp (e 1) (contMDiffAt_const.mul l)
  have j : (f ∘ (y * ·)) =ᶠ[𝓝 (1:X)] F ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I:=I) (1:X)] with x hx
    unfold F
    simp only [Function.comp_apply,e.left_inv hx]
  have b := horizontal_shift v c y 1
  rw [mul_one,horizontal_congr v j] at b
  have g : mulInvariantVectorField v 1 = v := by
    unfold mulInvariantVectorField
    rw [show (fun x : X => 1*x) = id by ext; simp,mfderiv_id]
    rfl
  unfold horizontal at b
  rw [g,mvfderiv_comp_apply _ (i.mdifferentiableAt (by simp))
    (k.mdifferentiableAt (by simp)),mvfderiv_eq_fderiv] at b
  exact b.symm

end Horizontal
end
end LiYau
