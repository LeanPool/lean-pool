/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RootContrastTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hellinger loss for matching strong finite-window densities -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace C173.Hierarchy

private theorem root_sq_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a-Real.sqrt b)^2 ≤ 4*(a-b)^2 +
       if a < 1/2 ∧ b < 1/2 then 1 else 0 := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hxa : x^2 = a := Real.sq_sqrt ha
  have hyb : y^2 = b := Real.sq_sqrt hb
  split
  next h =>
    have hV : (x-y)^2 ≤ 1 := Call26.root_difference_sq_le_one_on_bad x y (1/2)
      hx hy (by norm_num) (by rw [hxa]; exact h.1) (by rw [hyb]; exact h.2)
    exact hV.trans (le_add_of_nonneg_left (by positivity))
  next h =>
    have hg : (1/2 : ℝ) ≤ a ∨ (1/2 : ℝ) ≤ b := by
      by_cases ha' : a < 1/2
      · exact Or.inr (le_of_not_gt fun hb' ↦ h ⟨ha', hb'⟩)
      · exact Or.inl (le_of_not_gt ha')
    have hS : (1/2 : ℝ) ≤ x+y := by
      apply Call26.root_sum_ge_on_good x y (1/2) (1/2) hx hy (by norm_num)
      rwa [hxa,hyb]
    have h1 : 1 ≤ 4*(x+y)^2 := by nlinarith only [pow_le_pow_left₀ (by norm_num) hS 2]
    have h2 : a-b = (x+y)*(x-y) := by rw [← hxa,← hyb]; ring
    change (x-y)^2 ≤ 4*(a-b)^2 + 0
    rw [add_zero, h2, mul_pow, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) h1

variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

/-- Uniform quantitative square-root transfer. A finite first-order high
moment controls the low-density set; no reciprocal density is required. -/
theorem finite_hierarchy_hellinger_bound {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hpos : ∀ x, 0 ≤ f x ∧ 0 ≤ g x) (hD : MemLp (f - g) 2 Q)
    {p : ℕ} (hp : p ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (hClose : eLpNorm (f - 1) p Q ≤ ENNReal.ofReal a) :
    (∫ y, (Real.sqrt (f y)-Real.sqrt (g y))^2 ∂Q) ≤
      4*(lpNorm (f-g) 2 Q)^2+(2*a)^p := by
  let bad := {y | f y < 1/2 ∧ g y < 1/2}
  have hBad : MeasurableSet bad :=
    (measurableSet_lt hf measurable_const).inter (measurableSet_lt hg measurable_const)
  let q (y : Y) := (f y-g y)^2
  let z := bad.indicator (fun _ : Y ↦ (1 : ℝ))
  let e (y : Y) := (Real.sqrt (f y)-Real.sqrt (g y))^2
  have hE : Measurable e := ((Real.continuous_sqrt.measurable.comp hf).sub
    (Real.continuous_sqrt.measurable.comp hg)).pow_const 2
  have hQ : Integrable q Q := by
    simpa only [q, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      hD.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hZ : Integrable z Q := (integrable_const (1 : ℝ)).indicator hBad
  have hI : Integrable (fun x ↦ 4*q x + z x) Q := (hQ.const_mul 4).add hZ
  have hbound (y : Y) : e y ≤ 4*q y + z y := by
    have hb := root_sq_bound (f y) (g y) (hpos y).1 (hpos y).2
    by_cases hy : f y < 1/2 ∧ g y < 1/2
    · have hy' : y ∈ bad := hy
      simpa only [e, q, z, indicator_of_mem hy', ite_eq_left hy] using hb
    · have hy' : y ∉ bad := hy
      simpa only [e, q, z, indicator_of_notMem hy', ite_eq_right hy] using hb
  have hEi : Integrable e Q := hI.mono' hE.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound y)
  have hRoot : lpNorm (f-g) 2 Q = Real.sqrt (∫ y, q y ∂Q) := by
    rw [← toReal_eLpNorm, eLpNorm_two_eq_sqrt_integral_sq hD,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rfl
  have hQeq : (∫ y, q y ∂Q) = (lpNorm (f-g) 2 Q)^2 := by
    rw [hRoot, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hZeq : (∫ y, z y ∂Q) = (Q bad).toReal := by
    change (∫ x, bad.indicator (fun _ : Y ↦ (1:ℝ)) x ∂Q) = _
    rw [integral_indicator_const _ hBad]
    simp [Measure.real]
  have hTail : (Q bad).toReal ≤ (2*a)^p :=
    root_contrast_bad_measure_le (f := f) (g := g) hp ha hClose
  calc
    _ = ∫ y, e y ∂Q := rfl
    _ ≤ ∫ y, 4*q y+z y ∂Q := integral_mono hEi hI hbound
    _ = 4*(lpNorm (f-g) 2 Q)^2 + (Q bad).toReal := by
      rw [integral_add (hQ.const_mul 4) hZ, integral_const_mul, hQeq, hZeq]
    _ ≤ _ := add_le_add_right hTail _

end C173.Hierarchy
