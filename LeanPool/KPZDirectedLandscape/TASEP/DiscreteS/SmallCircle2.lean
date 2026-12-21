/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.SmallCircle
import LeanPool.KPZDirectedLandscape.TASEP.FContour.Exponential
import LeanPool.KPZDirectedLandscape.TASEP.FContour.Exponential2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-! Finite Laurent coefficient extraction on the small circle at arbitrary signed time. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem discrete_abs_poisson (t : ℝ) (m : ℕ) :
    ‖(poissonCoeff t m : ℂ)‖ = Real.exp (|t| - t) * ‖(poissonCoeff |t| m : ℂ)‖ := by
  have hexp : Real.exp (|t| - t) * Real.exp (-|t|) = Real.exp (-t) := by
    rw [← Real.exp_add, show |t| - t + -|t| = -t by ring]
  simp only [Complex.norm_real, Real.norm_eq_abs, poissonCoeff, Int.natCast_nonneg, ite_true,
    Int.toNat_natCast, abs_div, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_abs]
  rw [← hexp]
  ring

open Classical in
private theorem discrete_poisson_radial_summable (t r : ℝ) :
    Summable (fun m : ℕ => ‖(poissonCoeff t m : ℂ)‖ * r ^ (m : ℤ)) := by
  simpa only [discrete_abs_poisson t, mul_assoc] using
    (summable_schutz_exponential_radius (r := r) (abs_nonneg t)).mul_left (Real.exp (|t| - t))

open Classical in
private theorem discrete_small_circle_poisson_row (t : ℝ) (d : ℤ) (a : ℂ) (j : ℕ) :
    HasSum (fun m : ℕ => if (j : ℤ) + (m : ℤ) - (d + 1) = -1 then
      a * (poissonCoeff t m : ℂ) else 0)
      (a * (poissonCoeff t (d - j) : ℂ)) := by
  by_cases hd : 0 ≤ d - (j : ℤ)
  · let m₀ := (d - (j : ℤ)).toNat
    have hm₀ : (m₀ : ℤ) = d - j := Int.toNat_of_nonneg hd
    rw [← hm₀]
    refine (hasSum_ite_eq m₀ (a * (poissonCoeff t m₀ : ℂ))).congr_fun fun m => ?_
    have he : (j : ℤ) + m - (d + 1) = -1 ↔ m = m₀ := by omega
    by_cases hm : m = m₀
    · rw [ite_eq_left (he.mpr hm), ite_eq_left hm, hm]
    · rw [ite_eq_right (he.not.mpr hm), ite_eq_right hm]
  · rw [poissonCoeff, ite_eq_right hd, Complex.ofReal_zero, mul_zero]
    refine hasSum_zero.congr_fun fun m => ?_
    rw [ite_eq_right (by omega)]

open Classical in
theorem discrete_small_circle_coefficient (t : ℝ) (k d : ℤ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) :
    ((∮ w in C(0, r), (1 - w) ^ k * Complex.exp (t * (w - 1)) / w ^ (d + 1)) /
      (2 * Real.pi * Complex.I)) =
    ∑ j ∈ Finset.range (d.toNat + 1),
      (-1 : ℂ) ^ j * (polyChoose k j : ℂ) * (poissonCoeff t (d - j) : ℂ) := by
  let a := fun j : ℕ => (-1 : ℂ) ^ j * (polyChoose k j : ℂ)
  have hc := hasSum_schutz_circle_product hr (d + 1) a
    (fun m : ℕ => (poissonCoeff t m : ℂ)) (fun j => (j : ℤ)) (fun m => (m : ℤ))
    (fun z => (1 - z) ^ k) (fun z => Complex.exp (t * (z - 1))) _
    (summable_discrete_small_circle_binomial hr hr₁ k) (discrete_poisson_radial_summable t r)
    (fun _ hz => hasSum_discrete_small_circle_binomial (hz.symm ▸ hr₁) k)
    (fun z _ => hasSum_schutz_exponential t z)
    (fun j => discrete_small_circle_poisson_row t d (a j) j)
  refine hc.unique (hasSum_sum_of_ne_finset_zero (fun j hj => ?_))
  have hd : ¬ 0 ≤ d - (j : ℤ) := by
    have hj' : d.toNat + 1 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    omega
  rw [poissonCoeff, ite_eq_right hd, Complex.ofReal_zero, mul_zero]

end KPZDirectedLandscape.TASEP
