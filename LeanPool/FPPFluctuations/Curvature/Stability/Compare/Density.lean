/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A total-variation bound for a mixture of single-event conditionings. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

private theorem compare_memLp_indicator {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} [IsFiniteMeasure M] {E : Set Ω} (hE : MeasurableSet E) :
    MemLp (E.indicator (1 : Ω → ℝ)) 2 M := by
  apply MemLp.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    exact le_of_eq (norm_one : ‖(1 : ℝ)‖ = 1)
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

private theorem compare_integral_indicator_mul {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) {E H : Set Ω} (hE : MeasurableSet E) (hH : MeasurableSet H) :
    (∫ x, E.indicator (1 : Ω → ℝ) x * H.indicator (1 : Ω → ℝ) x ∂M) =
      M.real (E ∩ H) := by
  rw [← integral_indicator_one (hE.inter hH)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ H <;> simp [h₁, h₂]

private theorem compare_abs_covariance_le {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} [IsProbabilityMeasure M] {X : Ω → ℝ} (hX : MemLp X 2 M)
    {H : Set Ω} (hH : MeasurableSet H) :
    |covariance X (H.indicator (1 : Ω → ℝ)) M| ≤ Real.sqrt (variance X M) := by
  let Y := H.indicator (1 : Ω → ℝ)
  let X₀ := fun x => X x - ∫ z, X z ∂M
  let Y₀ := fun x => Y x - ∫ z, Y z ∂M
  have hY := compare_memLp_indicator (M := M) hH
  have hY₀ : MemLp Y₀ 2 M := hY.sub (memLp_const _)
  have hX₀ : MemLp X₀ 2 M := hX.sub (memLp_const _)
  have hnorm (x : Ω) : ‖Y₀ x‖ ≤ 1 := by
    change |Y x - ∫ z, Y z ∂M| ≤ 1
    rw [show (∫ z, Y z ∂M) = M.real H from integral_indicator_one hH]
    have hlo : 0 ≤ M.real H := ENNReal.toReal_nonneg
    have hhi : M.real H ≤ 1 := by
      simpa only [probReal_univ] using (measureReal_mono (μ := M) (subset_univ H))
    by_cases hx : x ∈ H
    · simp only [Y, indicator_of_mem hx, Pi.one_apply, abs_le]
      exact ⟨by linarith, by linarith⟩
    · simp only [Y, indicator_of_notMem hx, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hsq : (∫ x, Y₀ x ^ (2 : ℕ) ∂M) ≤ 1 := by
    calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂M :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
          (Eventually.of_forall fun x => by
            simpa only [Real.norm_eq_abs, sq_abs, one_pow] using
              pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2)
      _ = 1 := by simp
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := M)
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
      (show MemLp X₀ (ENNReal.ofReal 2) M by simpa using hX₀)
      (show MemLp Y₀ (ENNReal.ofReal 2) M by simpa using hY₀)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at hholder
  have hvariance : (∫ x, X₀ x ^ 2 ∂M) = variance X M :=
    (variance_eq_integral hX.aemeasurable).symm
  rw [hvariance] at hholder
  have hroot : Real.sqrt (∫ x, Y₀ x ^ 2 ∂M) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsq
  calc
    _ ≤ ∫ x, ‖X₀ x * Y₀ x‖ ∂M := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (variance X M) * Real.sqrt (∫ x, Y₀ x ^ 2 ∂M) := by
      simpa only [norm_mul, Real.norm_eq_abs] using hholder
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (variance X M))

/-- The probability changes under single-event conditionings sum to at most
the square root of the number of independent tests divided by their common
probability lower bound. Dividing by the number of tests gives a total
variation bound for the uniform mixture of these laws. -/
theorem compare_abs_sum_cond_sub_le {Ω ι : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsProbabilityMeasure M] (I : Finset ι) (E : ι → Set Ω)
    {p : ℝ} (hp : 0 < p) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hmin : ∀ i ∈ I, p ≤ M.real (E i))
    (hind : Set.Pairwise (↑I : Set ι) fun i j => IndepSet (E i) (E j) M)
    {H : Set Ω} (hH : MeasurableSet H) :
    |∑ i ∈ I, (M.real (E i ∩ H) / M.real (E i) - M.real H)| ≤
      Real.sqrt ((I.card : ℝ) / p) := by
  classical
  let X : ι → Ω → ℝ := fun i x => (E i).indicator (1 : Ω → ℝ) x / M.real (E i)
  let Y := H.indicator (1 : Ω → ℝ)
  have hX (i) (hi : i ∈ I) : MemLp (X i) 2 M :=
    by
    simpa only [X, div_eq_mul_inv] using (compare_memLp_indicator (M := M) (hE i hi)).mul_const
        (M.real (E i))⁻¹
  have hY := compare_memLp_indicator (M := M) hH
  have hcov (i) (hi : i ∈ I) :
      covariance (X i) Y M = M.real (E i ∩ H) / M.real (E i) - M.real H := by
    rw [covariance_fun_div_left, covariance_eq_sub (compare_memLp_indicator (hE i hi)) hY]
    change ((∫ x, (E i).indicator (1 : Ω → ℝ) x * H.indicator (1 : Ω → ℝ) x ∂M) -
      (∫ x, (E i).indicator (1 : Ω → ℝ) x ∂M) * ∫ x, H.indicator (1 : Ω → ℝ) x ∂M) /
      M.real (E i) = _
    rw [compare_integral_indicator_mul M (hE i hi) hH, integral_indicator_one (hE i hi),
      integral_indicator_one hH, sub_div, mul_comm (M.real (E i)), mul_div_cancel_right₀ _
      (hp.trans_le (hmin i hi)).ne']
  have hv (i) (hi : i ∈ I) : variance (X i) M ≤ p⁻¹ := by
    have hi₀ := hp.trans_le (hmin i hi)
    rw [← covariance_self (hX i hi).aemeasurable,
      covariance_fun_div_left, covariance_comm, covariance_fun_div_left,
      covariance_eq_sub (compare_memLp_indicator (hE i hi)) (compare_memLp_indicator (hE i hi))]
    change ((∫ x, (E i).indicator (1 : Ω → ℝ) x * (E i).indicator (1 : Ω → ℝ) x ∂M) -
      (∫ x, (E i).indicator (1 : Ω → ℝ) x ∂M) * (∫ x, (E i).indicator (1 : Ω → ℝ) x ∂M)) /
      M.real (E i) / M.real (E i) ≤ _
    rw [compare_integral_indicator_mul M (hE i hi) (hE i hi), inter_self,
      integral_indicator_one (hE i hi)]
    calc
      _ ≤ M.real (E i) / M.real (E i) / M.real (E i) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (sub_le_self _ (mul_self_nonneg _)) hi₀.le) hi₀.le
      _ = (M.real (E i))⁻¹ := by rw [div_self hi₀.ne', one_div]
      _ ≤ _ := inv_anti₀ hp (hmin i hi)
  have hoff (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) (hij : i ≠ j) :
      covariance (X i) (X j) M = 0 := by
    rw [covariance_fun_div_left, covariance_comm, covariance_fun_div_left,
      covariance_eq_sub (compare_memLp_indicator (hE j hj)) (compare_memLp_indicator (hE i hi))]
    change ((∫ x, (E j).indicator (1 : Ω → ℝ) x * (E i).indicator (1 : Ω → ℝ) x ∂M) -
      (∫ x, (E j).indicator (1 : Ω → ℝ) x ∂M) * (∫ x, (E i).indicator (1 : Ω → ℝ) x ∂M)) /
      M.real (E j) / M.real (E i) = _
    rw [compare_integral_indicator_mul M (hE j hj) (hE i hi), integral_indicator_one (hE j hj),
      integral_indicator_one (hE i hi)]
    simp only [measureReal_def, (hind hj hi hij.symm).measure_inter_eq_mul,
      ENNReal.toReal_mul, sub_self, zero_div]
  rw [Finset.sum_congr rfl fun i hi => (hcov i hi).symm, ← covariance_sum_left' hX hY]
  refine (compare_abs_covariance_le (memLp_finsetSum' I hX) hH).trans (Real.sqrt_le_sqrt ?_)
  rw [variance_sum' hX]
  calc
    _ = ∑ i ∈ I, variance (X i) M := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hoff i hi j hj hji.symm),
        covariance_self (hX i hi).aemeasurable]
    _ ≤ ∑ _i ∈ I, p⁻¹ := Finset.sum_le_sum hv
    _ = _ := by simp [div_eq_mul_inv]

end FPPCurvature
