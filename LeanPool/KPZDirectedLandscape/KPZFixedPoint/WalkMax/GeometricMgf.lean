/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The bilateral exponential moment of the centered geometric step (MQR, Appendix B). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem geometricStep_mgf :
    ∀ a : ℝ, -Real.log 2 < a →
      Integrable (fun j => Real.exp (a * centeredStep j)) geometricStep ∧
      (∫ j, Real.exp (a * centeredStep j) ∂geometricStep) =
        Real.exp a / (2 - Real.exp (-a)) := by
  intro a ha
  have hr : Real.exp (-a) < 2 := by
    calc
      Real.exp (-a) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have he (j : ℕ) :
      (1 / 2 : ℝ) ^ (j + 1) * Real.exp (a * centeredStep j) =
        (Real.exp a / 2) * (Real.exp (-a) / 2) ^ j := by
    rw [show a * centeredStep j = a + (j : ℝ) * -a by unfold centeredStep; ring,
      Real.exp_add, Real.exp_natCast_mul]
    simp only [div_eq_mul_inv, mul_pow, one_mul, pow_succ']
    ring
  have hs : HasSum (fun j : ℕ => (Real.exp a / 2) * (Real.exp (-a) / 2) ^ j)
      ((Real.exp a / 2) * (1 - Real.exp (-a) / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hi : Integrable (fun j => Real.exp (a * centeredStep j)) geometricStep := by
    apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    refine hs.summable.congr fun j => ?_
    rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _), he]
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simp only [geometricStep_real_singleton, smul_eq_mul, he, hs.tsum_eq]
  rw [← div_eq_mul_inv]
  apply (div_eq_div_iff (by linarith) (ne_of_gt (sub_pos.mpr hr))).2
  ring

end KPZDirectedLandscape.KPZFixedPoint
