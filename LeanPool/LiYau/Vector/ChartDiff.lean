/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import LeanPool.LiYau.Vector.DensityChart

/-! # Transport of vector derivatives and divergence through a density chart -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
namespace DensityChart
variable (h : DensityChart I μ ν e ρ)
omit [BorelSpace X] [BorelSpace E]

/-- The chart-coordinate vector field multiplied by the reference density. -/
def flux (e : OpenPartialHomeomorph X E) (ρ : E → ℝ) (v : Field I X) (z : E) :=
  ρ z • mvfderiv I e (e.symm z) (v.val (e.symm z))

/-- The negative divergence of the weighted field divided by the local density. -/
def negativeDiv (e : OpenPartialHomeomorph X E) (ρ : E → ℝ) (v : Field I X) (x : X) :=
  -(divE (flux e ρ v) (e x)) / ρ (e x)

include h

omit [FiniteDimensional ℝ E] in
theorem flux_smooth (v : Field I X) {z : E} (j : z ∈ e.target) :
    ContDiffAt ℝ ∞ (flux e ρ v) z := by
  have b := (h.forward _ (e.map_target j)).mvfderiv (v.property _) (by simp)
  exact (h.smooth z j).smul ((b.comp z (h.inverse _ j)).contDiffAt)

theorem negativeDiv_smooth (v : Field I X) (x : X) (j : x ∈ e.source) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (negativeDiv e ρ v) x := by
  have p := e.map_source j
  have c := (divE_smooth (h.flux_smooth v p)).neg.div (h.smooth _ p) (h.positive _ p).ne'
  exact c.contMDiffAt.comp x (h.forward _ j)

omit [FiniteDimensional ℝ E] in
theorem test_diff (v : Field I X) (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (s : tsupport f ⊆ e.source) (z : E) (j : z ∈ e.target) :
    fderiv ℝ (chartTest e f) z (flux e ρ v z) =
      ρ z * horizontal v f (e.symm z) := by
  have a : chartTest e f ∘ e =ᶠ[𝓝 (e.symm z)] f := by
    filter_upwards [e.open_source.mem_nhds (e.map_target j)] with x hx
    simp [chartTest,e.map_source hx,e.left_inv hx]
  have p := horizontal_congr v a
  unfold horizontal at p
  have t := (h.test_smooth c k s).contMDiff
  rw [mvfderiv_comp_apply _ ((t _).mdifferentiableAt (by simp))
    ((h.forward _ (e.map_target j)).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv,e.right_inv j] at p
  rw [flux,map_smul,smul_eq_mul]
  exact congrArg (ρ z * ·) p

end DensityChart
end VectorForm
end
end LiYau
