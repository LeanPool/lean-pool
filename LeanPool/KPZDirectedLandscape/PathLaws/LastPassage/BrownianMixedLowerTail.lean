/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianWrongExitRate
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-!
# Brownian mixed lower tail

The negative Chernoff step in Brownian tail route, step 4.
-/

@[expose] public section

namespace PathLaws.LastPassage

open MeasureTheory Set

/-- The negative Chernoff bound in Brownian tail route, step 4, follows from
an upper bound on the signed exponential moment of the mixed model. -/
theorem brownian_mixed_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (n a b x : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hba : b ≤ a) (_hx : 0 ≤ x)
    (hint : Integrable (fun ω => Real.exp (-(a - b) * F ω)) μ)
    (hmoment : (∫ ω, Real.exp (-(a - b) * F ω) ∂μ) ≤
      Real.exp (-(∫ u in b..a, n * u + n / u))) :
    μ.real {ω | F ω ≤ 2 * n - x / 2} ≤ Real.exp (-(a - b) * x / 2) := by
  -- The rate integrand is at least 2n on the positive interval.
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hrate : (a - b) * (2 * n) ≤ ∫ u in b..a, n * u + n / u := by
    have hm := intervalIntegral.integral_mono_on hba
      (intervalIntegrable_const (c := 2 * n))
      (brownian_rate_intervalIntegrable n n hb ha) (fun u hu => by
        have hu0 : 0 < u := lt_of_lt_of_le hb hu.1
        have hs : 0 ≤ (u - 1) ^ 2 / u := div_nonneg (sq_nonneg _) hu0.le
        have hid : (u - 1) ^ 2 / u = u + 1 / u - 2 := by
          field_simp;
          ring
        rw [hid] at hs
        have hp := mul_nonneg hn.le hs
        have heq : n * (u + 1 / u - 2) = n * u + n / u - 2 * n := by ring
        rw [heq] at hp
        linarith)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  -- Apply the negative-parameter Chernoff inequality and the moment bound.
  have hc := ProbabilityTheory.measure_le_le_exp_mul_mgf (X := F) (μ := μ)
    (t := -(a - b)) (2 * n - x / 2) (by linarith) hint
  calc
    _ ≤ Real.exp (-(-(a - b)) * (2 * n - x / 2)) *
        ProbabilityTheory.mgf F μ (-(a - b)) := hc
    _ ≤ Real.exp (-(-(a - b)) * (2 * n - x / 2)) *
        Real.exp (-(∫ u in b..a, n * u + n / u)) :=
      mul_le_mul_of_nonneg_left hmoment (Real.exp_pos _).le
    _ = Real.exp (-(-(a - b)) * (2 * n - x / 2) -
        (∫ u in b..a, n * u + n / u)) := by rw [← Real.exp_add]; congr 1
    _ ≤ Real.exp (-(a - b) * x / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hrate]

end PathLaws.LastPassage
