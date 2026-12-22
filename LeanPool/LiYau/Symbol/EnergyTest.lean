/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.RampTest

/-! # Spatial energy estimate for a subsolution with an upper bound -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable [BorelSpace X] [IsLocallyFiniteMeasure μ]
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
namespace Comparison
variable {w v : X → ℝ} {M B : ℝ} {u : ℝ → X → ℝ} {a t r : ℝ} {J : Set ℝ}
include s

theorem energy_test_positive (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (b : Continuous w) (i : ∀ x, f x ≤ w x) (q : Continuous v)
    (l : ∀ x, 0 < f x → v x ≤ A.operator s f x) :
    (∫ x, v x * (ramp (f x) * g x ^ 2) ∂μ) ≤
      ∫ x, w x ^ 2 * A.pair g g x ∂μ := by
  let z := (ramp ∘ f)*(g*g)
  have e : CMDiff ∞ z := (ramp_smooth.contMDiff.comp c).mul (d.mul d)
  have a : HasCompactSupport z := k.mul_right.mul_left
  have P := A.op_parts s c e a
  have y : Integrable (A.pair f z) μ := by
    rw [show A.pair f z = A.pair z f from funext (A.pair_comm _ _)]
    exact (A.pair_continuous e c).integrable_of_hasCompactSupport (A.pair_support _ a)
  have j := ((b.pow 2).mul (A.pair_continuous d d)).integrable_of_hasCompactSupport
    (μ:=μ) (A.pair_support _ k).mul_left
  have h : (∫ x, -(w x ^ 2 * A.pair g g x) ∂μ) ≤ ∫ x, A.pair f z x ∂μ :=
    integral_mono j.neg y (fun x => ramp_test A c d (i x))
  rw [P,integral_neg,neg_le_neg_iff] at h
  simp_rw [sq (g _)]
  refine le_trans ?_ h
  apply integral_mono ((q.mul e.continuous).integrable_of_hasCompactSupport a.mul_left)
    (((A.op_smooth s c).continuous.mul e.continuous).integrable_of_hasCompactSupport a.mul_left)
  intro x
  by_cases h : 0 < f x
  · exact mul_le_mul_of_nonneg_right (l x h)
      (mul_nonneg (ramp_nonneg _) (mul_self_nonneg _))
  simp [z,ramp_zero (le_of_not_gt h)]

theorem energy_test (c : CMDiff ∞ f) (d : CMDiff ∞ g) (k : HasCompactSupport g)
    (b : Continuous w) (i : ∀ x, f x ≤ w x) (q : Continuous v)
    (l : ∀ x, v x ≤ A.operator s f x) :
    (∫ x, v x * (ramp (f x) * g x ^ 2) ∂μ) ≤
      ∫ x, w x ^ 2 * A.pair g g x ∂μ :=
  energy_test_positive A s c d k b i q (fun x _ => l x)

end Comparison
end DiffusionSymbol
end
end LiYau
