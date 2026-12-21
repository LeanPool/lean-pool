/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The Poisson Laurent coefficients and their absolute sums on each radius. -/

public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem hasSum_schutz_exponential (t : ℝ) (z : ℂ) :
    HasSum (fun m : ℕ => (poissonCoeff t m : ℂ) * z ^ (m : ℤ))
      (Complex.exp ((t : ℂ) * (z - 1))) := by
  rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * z)).mul_left
    (Complex.exp (-(t : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, mul_comm (Complex.exp (-(t : ℂ)))] at hs
  refine hs.congr_fun fun m => ?_
  simp only [poissonCoeff, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_exp,
    Complex.ofReal_neg, zpow_natCast, mul_pow]
  ring

open Classical in
theorem summable_schutz_exponential_radius {t r : ℝ} (ht : 0 ≤ t) :
    Summable (fun m : ℕ => ‖(poissonCoeff t m : ℂ)‖ * r ^ (m : ℤ)) := by
  have hs := ((NormedSpace.expSeries_div_hasSum_exp (t * r)).mul_left (Real.exp (-t))).summable
  refine hs.congr fun m => ?_
  have hp : 0 ≤ poissonCoeff t m := by
    simp only [poissonCoeff, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    positivity
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  simp only [poissonCoeff,
    Int.natCast_nonneg, ite_true, Int.toNat_natCast, zpow_natCast, mul_pow]
  ring

end KPZDirectedLandscape.TASEP
