/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FContour.LargeCircle
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Extract the coefficient of a product of two absolutely convergent Laurent series. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem hasSum_schutz_circle_product {ι κ : Type*} [Countable ι] [Countable κ]
    {r : ℝ} (hr : 0 < r) (s : ℤ)
    (a : ι → ℂ) (b : κ → ℂ) (e : ι → ℤ) (g : κ → ℤ)
    (A B : ℂ → ℂ) (c : ι → ℂ)
    (ha : Summable fun i => ‖a i‖ * r ^ e i)
    (hb : Summable fun j => ‖b j‖ * r ^ g j)
    (hA : ∀ z : ℂ, ‖z‖ = r → HasSum (fun i => a i * z ^ e i) (A z))
    (hB : ∀ z : ℂ, ‖z‖ = r → HasSum (fun j => b j * z ^ g j) (B z))
    (hc : ∀ i, HasSum (fun j => if e i + g j - s = -1 then a i * b j else 0) (c i)) :
    HasSum c ((∮ z in C(0, r), A z * B z / z ^ s) / (2 * Real.pi * Complex.I)) := by
  let coeff : ι × κ → ℂ := fun p => a p.1 * b p.2
  let power : ι × κ → ℤ := fun p => e p.1 + g p.2 - s
  have ha0 : 0 ≤ fun i => ‖a i‖ * r ^ e i := fun i =>
    mul_nonneg (norm_nonneg _) (zpow_nonneg hr.le _)
  have hb0 : 0 ≤ fun j => ‖b j‖ * r ^ g j := fun j =>
    mul_nonneg (norm_nonneg _) (zpow_nonneg hr.le _)
  have hbound : Summable fun p => ‖coeff p‖ * r ^ power p := by
    refine ((ha.mul_of_nonneg hb ha0 hb0).div_const (r ^ s)).congr (fun p => ?_)
    dsimp only [coeff, power]
    rw [norm_mul, zpow_sub₀ hr.ne', zpow_add₀ hr.ne']
    ring
  have hseries (z : ℂ) (hz : ‖z‖ = r) :
      HasSum (fun p => coeff p * z ^ power p) (A z * B z / z ^ s) := by
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact hr.ne' hz.symm
    have ha' : Summable (fun i => ‖a i * z ^ e i‖) := by
      simpa only [norm_mul, Complex.norm_zpow, hz] using ha
    have hb' : Summable (fun j => ‖b j * z ^ g j‖) := by
      simpa only [norm_mul, Complex.norm_zpow, hz] using hb
    have hh := ((hA z hz).mul (hB z hz) (summable_mul_of_summable_norm ha' hb')).div_const (z ^ s)
    refine hh.congr_fun fun p => ?_
    dsimp only [coeff, power]
    rw [zpow_sub₀ hz0, zpow_add₀ hz0]
    ring
  have hint := (hasSum_schutz_circle_integral hr coeff power _ hbound hseries).div_const
    (2 * Real.pi * Complex.I)
  simp_rw [schutz_circle_integral_monomial hr] at hint
  exact hint.prod_fiberwise hc

end KPZDirectedLandscape.TASEP
