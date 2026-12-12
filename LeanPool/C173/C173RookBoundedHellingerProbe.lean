/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyFinal
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith

/-! # A unit-bounded finite-coordinate probe lower-bounds native Hellinger -/
@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace C173.RookPath
open Hierarchy

private theorem young_root_product {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    |a-b| ≤ t * (a + b) + (Real.sqrt a-Real.sqrt b) ^ 2/(2 * t) := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have ha' : A ^ 2 = a := Real.sq_sqrt ha
  have hb' : B ^ 2 = b := Real.sq_sqrt hb
  have hs : (A + B) ^ 2 ≤ 2 * (a + b) := by nlinarith only [sq_nonneg (A-B), ha', hb']
  calc
    |a-b| = |A-B| * (A + B) := by
      rw [← ha', ← hb', show A ^ 2-B ^ 2 = (A-B) * (A + B) by ring, abs_mul, abs_of_nonneg
        (add_nonneg hA hB)]
    _ ≤ t * (a + b) + (A-B) ^ 2/(2 * t) := by
      apply (sub_le_iff_le_add').1
      apply (le_div_iff₀ (show 0 < 2 * t by positivity)).2
      have hq := sq_nonneg (|A-B|-t * (A + B))
      have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg t)
      have hq' : 0 ≤ |A-B| ^ 2 - 2*|A-B| * t * (A + B) + t ^ 2 * (A + B) ^ 2 := by
        nlinarith only [hq]
      rw [sq_abs] at hq'
      nlinarith only [hq', hh]

/-- Integrating a real probe against the actual RN density is physical
expectation under its dominated law. -/
theorem probe_integral_rnDeriv {Y : Type*} [MeasurableSpace Y]
    {Q P : Measure Y} [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (hP : P ≪ Q) (b : Y → ℝ) :
    (∫ y, (P.rnDeriv Q y).toReal * b y ∂Q) = ∫ y, b y ∂P := by
  have he := integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv P Q)
    (Measure.rnDeriv_lt_top P Q) (g := b)
  rw [Measure.withDensity_rnDeriv_eq P Q hP] at he
  exact he.symm

/-- Unit-bounded probes times real RN densities are integrable. -/
theorem probed_rnDeriv_integrable {Y : Type*} [MeasurableSpace Y]
    {Q P : Measure Y} [IsFiniteMeasure P] {b : Y → ℝ}
    (hb : Measurable b) (hB : ∀ y, |b y| ≤ 1) :
    Integrable (fun y ↦ (P.rnDeriv Q y).toReal * b y) Q := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P Q).aemeasurable (Measure.lintegral_rnDeriv_lt_top P Q).ne
  refine hi.mono' ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv P Q)).mul
    hb).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hB y)

/-- In the manuscript's no-half convention the squared expectation gap of
any unit-bounded probe is at most four times the squared Hellinger distance.
This implication needs no likelihood floor. -/
theorem probe_gap_sq_le_four_hellinger {Y : Type*} [MeasurableSpace Y]
    {Q P S : Measure Y} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    (hP : P ≪ Q) (hS : S ≪ Q) {b : Y → ℝ} (hb : Measurable b)
    (hB : ∀ y, |b y| ≤ 1) :
    ((∫ y, b y ∂P) - ∫ y, b y ∂S) ^ 2 ≤ 4 * hierarchySquaredHellinger Q P S := by
  let f (y : Y) := (P.rnDeriv Q y).toReal
  let g (y : Y) := (S.rnDeriv Q y).toReal
  let e (y : Y) := (Real.sqrt (f y)-Real.sqrt (g y)) ^ 2
  have hfm : Measurable f := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hgm : Measurable g := ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hem : Measurable e := ((Real.continuous_sqrt.measurable.comp hfm).sub
    (Real.continuous_sqrt.measurable.comp hgm)).pow_const 2
  have hf : ∀ y, 0 ≤ f y := fun _ ↦ ENNReal.toReal_nonneg
  have hg : ∀ y, 0 ≤ g y := fun _ ↦ ENNReal.toReal_nonneg
  have hfi : Integrable f Q := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P Q).aemeasurable (Measure.lintegral_rnDeriv_lt_top P Q).ne
  have hgi : Integrable g Q := integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv S Q).aemeasurable (Measure.lintegral_rnDeriv_lt_top S Q).ne
  have hei : Integrable e Q := (hfi.add hgi).mono' hem.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      change ‖e y‖ ≤ f y + g y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hA := Real.sq_sqrt (hf y)
      have hB := Real.sq_sqrt (hg y)
      have hAB := mul_nonneg (Real.sqrt_nonneg (f y)) (Real.sqrt_nonneg (g y))
      change (Real.sqrt (f y)-Real.sqrt (g y)) ^ 2 ≤ _
      nlinarith only [hA, hB, hAB])
  have hfp : Integrable (fun y ↦ f y * b y) Q := probed_rnDeriv_integrable hb hB
  have hgp : Integrable (fun y ↦ g y * b y) Q := probed_rnDeriv_integrable hb hB
  let Δ := (∫ y, b y ∂P) - ∫ y, b y ∂S
  let K := ∫ y, e y ∂Q
  have hΔ : Δ = ∫ y, (f y * b y-g y * b y) ∂Q := by
    rw [integral_sub hfp hgp]
    exact (congrArg₂ (· - ·) (probe_integral_rnDeriv hP b)
      (probe_integral_rnDeriv hS b)).symm
  have hF : (∫ y, f y ∂Q) = 1 := by
    rw [show (∫ y, f y ∂Q) = P.real Set.univ from Measure.integral_toReal_rnDeriv hP, probReal_univ]
  have hG : (∫ y, g y ∂Q) = 1 := by
    rw [show (∫ y, g y ∂Q) = S.real Set.univ from Measure.integral_toReal_rnDeriv hS, probReal_univ]
  have hYoung (t : ℝ) (ht : 0 < t) : |Δ| ≤ 2 * t + K/(2 * t) := by
    rw [hΔ]
    calc
      |∫ y, (f y * b y-g y * b y) ∂Q| ≤ ∫ y, ‖f y * b y-g y * b y‖ ∂Q := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Q)
          (fun y ↦ f y * b y-g y * b y)
      _ ≤ ∫ y, t * (f y + g y) + e y/(2 * t) ∂Q := by
        have hEI : Integrable (fun y ↦ e y/(2 * t)) Q := by
          simpa only [div_eq_mul_inv] using hei.mul_const ((2 * t)⁻¹)
        have hLE : Integrable (fun y ↦ t * (f y + g y)) Q := (hfi.add hgi).const_mul t
        have hdom : Integrable (fun y ↦ t * (f y + g y) + e y/(2 * t)) Q := hLE.add hEI
        apply integral_mono (hfp.sub hgp).norm hdom
        intro y
        change ‖f y * b y-g y * b y‖ ≤ t * (f y + g y) + e y/(2 * t)
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hB y)).trans (young_root_product (hf
          y) (hg y) ht)
      _ = 2 * t + K/(2 * t) := by
        have hEI : Integrable (fun y ↦ e y/(2 * t)) Q := by
          simpa only [div_eq_mul_inv] using hei.mul_const ((2 * t)⁻¹)
        have hLE : Integrable (fun y ↦ t * (f y + g y)) Q := (hfi.add hgi).const_mul t
        rw [integral_add hLE hEI, integral_const_mul, integral_add hfi hgi, hF, hG, integral_div]
        change t * (1 + 1) + K/(2 * t) = _
        ring
  change Δ ^ 2 ≤ 4 * K
  by_cases h : Δ = 0
  · rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (integral_nonneg fun y ↦ sq_nonneg _)
  · have hpos : 0 < |Δ| := abs_pos.mpr h
    have hh := hYoung (|Δ|/4) (by positivity)
    have hhh : |Δ|/2 ≤ K/(2 * (|Δ|/4)) := by linarith only [hh]
    rw [le_div_iff₀ (by positivity : 0 < 2 * (|Δ|/4))] at hhh
    rw [← sq_abs Δ]
    nlinarith only [hhh]

end C173.RookPath
