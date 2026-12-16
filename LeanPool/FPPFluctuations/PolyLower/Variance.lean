/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Induction.Tools

/-! # Variance estimates for the covariance argument

The fluctuation norm bounds the standard deviation of passage time. For a finite
sum of regional indicators, only pairs in the same dependence neighborhoods
contribute to its variance. -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Filter
open FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The passage-time standard deviation is at most twice its fluctuation scale. -/
theorem sqrt_variance_TRV_le_two_mul_qScale (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    Real.sqrt (variance (X.TRV s) X.P) ≤ 2 * qScale X s := by
  let A := {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|X.TRV s ω - s| / a)) ∂X.P ≤ 2}
  have hY := Proofs.Induction.aemeasurable_abs_TRV_sub X s
  have hIsOs (a : ℝ) (ha : a ∈ A) : Cited.IsOs X.P 1 a (fun ω => |X.TRV s ω - s|) :=
    ⟨hY, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using ha.2⟩
  have hA : A.Nonempty := by
    obtain ⟨C, hC, hBound⟩ := Proofs.Induction.abs_TRV_sub_le X
    let a := C * s / Real.log 2
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 < a := div_pos (mul_pos hC (zero_lt_one.trans_le hs)) hlog
    have hOs := Proofs.Induction.isOs_one_of_le hY ha (ae_of_all _ fun ω => show
        |X.TRV s ω - s| ≤ a * Real.log 2 by
      rw [div_mul_cancel₀ _ hlog.ne']
      exact hBound s (zero_le_one.trans hs) ω)
    exact ⟨a, ha, by simpa only [Real.rpow_one, max_eq_left (abs_nonneg (_ : ℝ))] using hOs.2⟩
  suffices h : Real.sqrt (variance (X.TRV s) X.P) / 2 ≤ sInf A by
    change Real.sqrt (variance (X.TRV s) X.P) ≤ 2 * sInf A
    linarith only [h]
  refine le_csInf hA fun a ha => (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
  have hvar := Proofs.Induction.evariance_le_of_isOs_one
    (IsotropicVariance.Infra.TimeConstant.memLp_TRV X s) ha.1 (hIsOs a ha)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar
  rw [ENNReal.toReal_ofReal (by positivity)] at hReal
  change variance (X.TRV s) X.P ≤ _ at hReal
  rw [mul_comm a]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by linarith only [ha.1], ?_⟩
  have hscale : a * 2 ^ 1 * (a * 2 ^ 1) = 4 * a ^ 2 := by ring
  linarith only [hReal, hscale]

/-- Cauchy–Schwarz for the centered variables in a covariance. -/
theorem abs_covariance_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : Ω → ℝ}
    (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    |cov[F, G; P]| ≤ Real.sqrt (variance F P) * Real.sqrt (variance G P) := by
  let f : Ω → ℝ := fun ω => F ω - ∫ x, F x ∂P
  let g : Ω → ℝ := fun ω => G ω - ∫ x, G x ∂P
  have hf : MemLp f 2 P := hF.sub (memLp_const _)
  have hg : MemLp g 2 P := hG.sub (memLp_const _)
  have hHolder := integral_mul_norm_le_Lp_mul_Lq (μ := P) (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff]) (by simpa using hf) (by simpa using hg)
  have hfvar : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P) = variance F P := by
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, f]
    exact (variance_eq_integral hF.aemeasurable).symm
  have hgvar : (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂P) = variance G P := by
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, g]
    exact (variance_eq_integral hG.aemeasurable).symm
  change |∫ ω, f ω * g ω ∂P| ≤ _
  calc
    _ ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P := by
      simpa only [norm_mul, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := P) (f := fun ω => f ω * g ω)
    _ ≤ _ := by
      rw [hfvar, hgvar] at hHolder
      simpa only [Real.sqrt_eq_rpow] using hHolder

/-- If every indicator is independent of all but at most `D` of the other
indicators, the variance is at most `D` times the size of the family. -/
theorem variance_sum_indicators_le_of_dependence {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι)
    (G : ι → Set Ω) (hG : ∀ i ∈ s, MeasurableSet (G i)) (neighbors : ι → Finset ι) (D : ℕ)
    (hD : ∀ i ∈ s, (neighbors i).card ≤ D)
    (hInd : ∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i →
      (G i).indicator (fun _ => (1 : ℝ)) ⟂ᵢ[P] (G j).indicator (fun _ => (1 : ℝ))) :
    variance (fun ω => ∑ i ∈ s, (G i).indicator (fun _ => (1 : ℝ)) ω) P ≤
      (s.card : ℝ) * D := by
  classical
  let I : ι → Ω → ℝ := fun i => (G i).indicator (fun _ => 1)
  have hI : ∀ i ∈ s, MemLp (I i) 2 P :=
    fun i hi => (memLp_const _).indicator (hG i hi).nullMeasurableSet
  have hvar : ∀ i ∈ s, variance (I i) P ≤ 1 := by
    intro i hi
    refine (variance_le_expectation_sq (hI i hi).aestronglyMeasurable).trans ?_
    have hBound (ω : Ω) : (I i ω) ^ 2 ≤ 1 := by
      by_cases h : ω ∈ G i <;> simp [I, h]
    have hPower : Integrable (fun ω => (I i ω) ^ 2) P := by
      simp_rw [pow_two]
      exact (hI i hi).integrable_mul (hI i hi)
    simpa only [Pi.pow_apply, integral_const, probReal_univ, one_smul] using
      integral_mono hPower (integrable_const (1 : ℝ)) hBound
  have hCov (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      cov[I i, I j; P] ≤ 1 := by
    have hsqrt (k : ι) (hk : k ∈ s) : Real.sqrt (variance (I k) P) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hvar k hk)
    have hcov := abs_covariance_le_sqrt_variance_mul (hI i hi) (hI j hj)
    refine (le_abs_self _).trans (hcov.trans ?_)
    simpa only [one_mul] using
      mul_le_mul (hsqrt i hi) (hsqrt j hj) (Real.sqrt_nonneg _) zero_le_one
  change variance (fun ω => ∑ i ∈ s, I i ω) P ≤ _
  rw [variance_fun_sum' hI]
  calc
    _ ≤ ∑ i ∈ s, (D : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ neighbors i), Finset.sum_eq_zero
        (s := s.filter (· ∉ neighbors i)) (f := fun j => cov[I i, I j; P])]
      · rw [add_zero]
        calc
          _ ≤ ∑ j ∈ s.filter (· ∈ neighbors i), (1 : ℝ) :=
            Finset.sum_le_sum fun j hj => hCov i j hi (Finset.mem_filter.mp hj).1
          _ ≤ (D : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2).trans (hD i
            hi)
      · intro j hj
        have h := Finset.mem_filter.mp hj
        exact (hInd i hi j h.1 h.2).covariance_eq_zero (hI i hi) (hI j h.1)
    _ = _ := by simp

end FPPFluctuations.PolyLower
