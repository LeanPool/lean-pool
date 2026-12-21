/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShapeRateBounds
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Ring

/-!
# The balanced Brownian upper-tail probability bound

Brownian proof route, step 2 (`cor:BDPLyapunov`, `cor:BDPfinitenbound`):
transfer a mixed-boundary MGF estimate to the bulk and apply Chernoff at the
characteristic optimizer. The observable `Y` represents the mixed model at
that optimizer. Its construction, bulk domination, exponential integrability,
and cumulant bound remain explicit inputs.

The zero-displacement case needs only the probability-measure assumption,
so a future model supplying mixed observables only at positive tilts suffices.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {n T x : ℝ}

-- The notation is local; exported statements contain the optimizer formula.
local notation "θ" => Real.sqrt (x * (x + 4 * Real.sqrt (n * T))) / T

/-- The exact integral upper-tail bound in Brownian proof route, step 2
(`cor:BDPLyapunov`), conditional on the mixed-boundary inputs at the
characteristic optimizer. The rate integral is interval integrable. -/
theorem brownian_balanced_upper_tail (hn : 0 < n) (hT : 0 < T) (hx : 0 ≤ x)
    (hXY : X ≤ᵐ[μ] Y)
    (hXint : Integrable (fun ω => Real.exp (θ * X ω)) μ)
    (hYint : Integrable (fun ω => Real.exp (θ * Y ω)) μ)
    (hmgf : mgf Y μ θ ≤ Real.exp (brownianShapeCumulant n T hn hT θ)) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))
      volume 0 x ∧
    μ.real {ω | 2 * Real.sqrt (n * T) + x ≤ X ω} ≤
      Real.exp (-((1 / T) *
        ∫ v in 0..x, Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))) := by
  -- The accepted characteristic optimizer is nonnegative, including at zero.
  have hθ := (brownian_optimizer_characteristic hn hT hx).1
  -- Bulk domination transfers the mixed-boundary MGF estimate.
  have hbulk : mgf X μ θ ≤ Real.exp (brownianShapeCumulant n T hn hT θ) :=
    (mgf_mono_of_nonneg hXY hθ hYint).trans hmgf
  -- Chernoff at this tilt gives the optimized cumulant expression.
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := μ)
    (2 * Real.sqrt (n * T) + x) hθ hXint
  have hoptimized : μ.real {ω | 2 * Real.sqrt (n * T) + x ≤ X ω} ≤
      Real.exp (-(θ * (2 * Real.sqrt (n * T) + x) -
        brownianShapeCumulant n T hn hT θ)) := by
    calc
      _ ≤ Real.exp (-θ * (2 * Real.sqrt (n * T) + x)) *
          Real.exp (brownianShapeCumulant n T hn hT θ) :=
        hchernoff.trans (mul_le_mul_of_nonneg_left hbulk (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  -- The accepted optimizer identity supplies the integral and its integrability.
  obtain ⟨hi, hid⟩ := brownian_optimizer_identity hn hT hx
  exact ⟨hi, by simpa only [hid] using hoptimized⟩

/-- The zero-displacement case of Brownian proof route, step 2, with the rate
integrability statement and without a mixed-boundary input. -/
theorem brownian_balanced_upper_tail_zero (n T : ℝ) (X : Ω → ℝ) :
    IntervalIntegrable (fun v : ℝ => Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))
      volume 0 0 ∧
    μ.real {ω | 2 * Real.sqrt (n * T) + 0 ≤ X ω} ≤
      Real.exp (-((1 / T) *
        ∫ v in (0 : ℝ)..0, Real.sqrt (v * (v + 4 * Real.sqrt (n * T))))) := by
  -- The interval is empty and every event has probability at most one.
  refine ⟨brownian_shape_intervalIntegrable n T (le_refl 0), ?_⟩
  simpa only [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero]
    using (measureReal_le_one (μ := μ) (s := {ω | 2 * Real.sqrt (n * T) + 0 ≤ X ω}))

/-- The quadratic upper-tail bound of Brownian proof route, step 2
(`cor:BDPfinitenbound`), with the exact exponent `x²/(2T)`. -/
theorem brownian_balanced_upper_tail_quadratic (hn : 0 < n) (hT : 0 < T)
    (hx : 0 ≤ x) (hXY : X ≤ᵐ[μ] Y)
    (hXint : Integrable (fun ω => Real.exp (θ * X ω)) μ)
    (hYint : Integrable (fun ω => Real.exp (θ * Y ω)) μ)
    (hmgf : mgf Y μ θ ≤ Real.exp (brownianShapeCumulant n T hn hT θ)) :
    μ.real {ω | 2 * Real.sqrt (n * T) + x ≤ X ω} ≤
      Real.exp (-(x ^ 2 / (2 * T))) := by
  -- Apply the probability bound and the accepted quadratic rate bound.
  have htail := (brownian_balanced_upper_tail hn hT hx hXY hXint hYint hmgf).2
  have hrate := brownian_optimized_exponent_ge_quadratic hn hT hx
  rw [(brownian_optimizer_identity hn hT hx).2] at hrate
  exact htail.trans (Real.exp_le_exp.mpr (neg_le_neg hrate))

/-- The three-halves upper-tail bound of Brownian proof route, step 2
(`cor:BDPfinitenbound`), with the exact coefficient
`(4/3) n^(1/4) T^(-3/4)` from the accepted rate bound. -/
theorem brownian_balanced_upper_tail_three_halves (hn : 0 < n) (hT : 0 < T)
    (hx : 0 ≤ x) (hXY : X ≤ᵐ[μ] Y)
    (hXint : Integrable (fun ω => Real.exp (θ * X ω)) μ)
    (hYint : Integrable (fun ω => Real.exp (θ * Y ω)) μ)
    (hmgf : mgf Y μ θ ≤ Real.exp (brownianShapeCumulant n T hn hT θ)) :
    μ.real {ω | 2 * Real.sqrt (n * T) + x ≤ X ω} ≤
      Real.exp (-((4 / 3 : ℝ) * n ^ ((1 : ℝ) / 4) *
        T ^ (-(3 : ℝ) / 4) * x ^ ((3 : ℝ) / 2))) := by
  -- Apply the probability bound and the accepted three-halves rate bound.
  have htail := (brownian_balanced_upper_tail hn hT hx hXY hXint hYint hmgf).2
  have hrate := brownian_optimized_exponent_ge_three_halves hn hT hx
  rw [(brownian_optimizer_identity hn hT hx).2] at hrate
  exact htail.trans (Real.exp_le_exp.mpr (neg_le_neg hrate))

end PathLaws.LastPassage
