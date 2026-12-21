/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartDiff

/-! # Divergence formula for tests confined to a smooth density chart -/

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
omit [BorelSpace X]

include h
variable [ν.IsAddHaarMeasure]

theorem parts (v : Field I X) (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (s : tsupport f ⊆ e.source) :
    (∫ x, horizontal v f x ∂μ) = ∫ x, negativeDiv e ρ v x * f x ∂μ := by
  let G := fun x => negativeDiv e ρ v x * f x
  have C : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases j : x ∈ tsupport f
    · exact (h.negativeDiv_smooth v x (s j)).continuousAt.mul (c x).continuousAt
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp j] with y hy
    simp [G,hy]
  have r : tsupport (horizontal v f) ⊆ tsupport f :=
    closure_minimal (fun x hx => by_contra fun j => hx (off v j)) (isClosed_tsupport _)
  have J := chart_support k s
  have U : (∫ x, horizontal v f x ∂μ) =
      ∫ z, fderiv ℝ (chartTest e f) z (flux e ρ v z) ∂ν := by
    rw [h.integral _ (horizontal_continuous v c) (compact _ k) (r.trans s),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=e.target)
        (f:=fun z => fderiv ℝ (chartTest e f) z (flux e ρ v z)) (fun z hz => by
        have i : z ∉ tsupport (fderiv ℝ (chartTest e f)) :=
          fun j => hz (J.2 (tsupport_fderiv_subset ℝ j))
        simp [image_eq_zero_of_notMem_tsupport i])]
    exact setIntegral_congr_fun e.open_target.measurableSet
      fun z hz => (h.test_diff v c k s z hz).symm
  rw [U,divE_integral ν J.1 (h.test_smooth c k s) (fun z hz => h.flux_smooth v (J.2 hz)),
    ← integral_neg,h.integral G C k.mul_left (tsupport_mul_subset_right.trans s)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=e.target) (fun z hz => by
    simp [chartTest,hz])]
  apply setIntegral_congr_fun e.open_target.measurableSet
  intro z hz
  simp only [G,negativeDiv,e.right_inv hz,chartTest,indicator_of_mem hz,Function.comp_apply]
  have := h.positive z hz
  field_simp

end DensityChart
end VectorForm
end
end LiYau
