/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Second moments of finite sums of normalized indicators with bounded dependence. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace FPPLattice

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The centered indicator of an event, divided by its probability before centering. -/
@[expose] def intVarianceScore (P : Measure Ω) (G : Set Ω) (ω : Ω) : ℝ :=
  G.indicator (fun _ => 1) ω / (P G).toReal - 1

private theorem intVariance_indicator_memLp (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) :
    MemLp (G.indicator (fun _ => (1 : ℝ))) 2 P :=
  memLp_indicator_const 2 hG.nullMeasurableSet 1 (Or.inr (measure_ne_top P G))

theorem intVariance_score_memLp (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) : MemLp (intVarianceScore P G) 2 P := by
  unfold intVarianceScore
  simpa only [div_eq_mul_inv, Pi.sub_def] using
    ((intVariance_indicator_memLp P hG).mul_const (P G).toReal⁻¹).sub (memLp_const (1 : ℝ))

private theorem intVariance_indicator_integral (P : Measure Ω) {G : Set Ω}
    (hG : MeasurableSet G) : (∫ ω, G.indicator (fun _ => (1 : ℝ)) ω ∂P) = (P G).toReal := by
  rw [integral_indicator_const 1 hG, smul_eq_mul, mul_one, Measure.real]

omit [MeasurableSpace Ω] in
private theorem intVariance_indicator_mul (G H : Set Ω) :
    (G.indicator (fun _ => (1 : ℝ))) * (H.indicator (fun _ => (1 : ℝ))) =
      (G ∩ H).indicator (fun _ => 1) := by
  ext ω
  by_cases hg : ω ∈ G <;> by_cases hh : ω ∈ H <;> simp [hg, hh]

private theorem intVariance_score_covariance (P : Measure Ω) [IsProbabilityMeasure P]
    {G H : Set Ω} (hG : MeasurableSet G) (hH : MeasurableSet H) :
    covariance (intVarianceScore P G) (intVarianceScore P H) P =
      ((P (G ∩ H)).toReal - (P G).toReal * (P H).toReal) / (P G).toReal / (P H).toReal := by
  unfold intVarianceScore
  rw [covariance_sub_const_left
      ((intVariance_indicator_memLp P hG).integrable (by norm_num) |>.div_const _),
    covariance_sub_const_right
      ((intVariance_indicator_memLp P hH).integrable (by norm_num) |>.div_const _),
    covariance_fun_div_left, covariance_fun_div_right,
    covariance_eq_sub (intVariance_indicator_memLp P hG) (intVariance_indicator_memLp P hH),
    intVariance_indicator_mul, intVariance_indicator_integral P (hG.inter hH),
    intVariance_indicator_integral P hG, intVariance_indicator_integral P hH]
  ring

private theorem intVariance_score_var_le (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) {p : ℝ} (hp : 0 < p) (hprob : p ≤ (P G).toReal) :
    variance (intVarianceScore P G) P ≤ p⁻¹ := by
  have hm : 0 < (P G).toReal := hp.trans_le hprob
  rw [← covariance_self (intVariance_score_memLp P hG).aemeasurable,
    intVariance_score_covariance P hG hG, inter_self]
  calc
    _ = (P G).toReal⁻¹ - 1 := by field_simp
    _ ≤ (P G).toReal⁻¹ := sub_le_self _ zero_le_one
    _ ≤ p⁻¹ := inv_anti₀ hp hprob

private theorem intVariance_score_covariance_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {G H : Set Ω} (hG : MeasurableSet G) (hH : MeasurableSet H) (h : IndepSet G H P) :
    covariance (intVarianceScore P G) (intVarianceScore P H) P = 0 := by
  rw [intVariance_score_covariance P hG hH, h.measure_inter_eq_mul,
    ENNReal.toReal_mul, sub_self, zero_div, zero_div]

theorem intVariance_abs_covariance_le (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |covariance X Y P| ≤ Real.sqrt (variance X P) * Real.sqrt (variance Y P) := by
  let U := fun ω => X ω - ∫ z, X z ∂P
  let V := fun ω => Y ω - ∫ z, Y z ∂P
  have hU : MemLp U 2 P := hX.sub (memLp_const _)
  have hV : MemLp V 2 P := hY.sub (memLp_const _)
  calc
    |covariance X Y P| = ‖∫ ω, U ω * V ω ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖U ω‖ * ‖V ω‖ ∂P := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (μ := P) (fun ω => U ω * V ω)
    _ ≤ Real.sqrt (variance X P) * Real.sqrt (variance Y P) := by
      have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hU : MemLp U (ENNReal.ofReal 2) P)
        (by simpa only [ENNReal.ofReal_ofNat] using hV : MemLp V (ENNReal.ofReal 2) P)
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow,
        variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable, U, V] using hh

theorem intVariance_score_sum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (G : ι → Set Ω) (B : ι → Finset ι)
    (hG : ∀ a, MeasurableSet (G a)) {p : ℝ} (hp : 0 < p)
    (hprob : ∀ a ∈ s, p ≤ (P (G a)).toReal)
    (hB : ∀ a ∈ s, ∀ b ∈ s, b ∉ B a → IndepSet (G a) (G b) P)
    (D : ℕ) (hD : ∀ a ∈ s, (B a).card ≤ D) :
    variance (fun ω => ∑ a ∈ s, intVarianceScore P (G a) ω) P ≤
      (s.card : ℝ) * (D : ℝ) * p⁻¹ := by
  classical
  let X a := intVarianceScore P (G a)
  have hl (a : ι) : MemLp (X a) 2 P := intVariance_score_memLp P (hG a)
  have hs : MemLp (fun ω => ∑ a ∈ s, X a ω) 2 P := by
    convert memLp_finsetSum' s (fun a _ => hl a) using 1
    funext ω
    exact (Finset.sum_apply _ _ _).symm
  rw [← covariance_self hs.aemeasurable,
    covariance_fun_sum_fun_sum' (fun a _ => hl a) (fun a _ => hl a)]
  calc
    _ ≤ ∑ a ∈ s, (D : ℝ) * p⁻¹ := by
      refine Finset.sum_le_sum fun a ha => ?_
      calc
        _ ≤ ∑ b ∈ s, if b ∈ B a then p⁻¹ else 0 := by
          refine Finset.sum_le_sum fun b hb => ?_
          by_cases h : b ∈ B a
          · rw [ite_eq_left h]
            have hx := Real.sqrt_le_sqrt (intVariance_score_var_le P (hG a) hp (hprob a ha))
            have hy := Real.sqrt_le_sqrt (intVariance_score_var_le P (hG b) hp (hprob b hb))
            calc
              _ ≤ |covariance (X a) (X b) P| := le_abs_self _
              _ ≤ _ := intVariance_abs_covariance_le P (hl a) (hl b)
              _ ≤ Real.sqrt p⁻¹ * Real.sqrt p⁻¹ :=
                mul_le_mul hx hy (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = p⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hp.le)
          · rw [ite_eq_right h, intVariance_score_covariance_zero P (hG a) (hG b) (hB a ha b hb h)]
        _ ≤ _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card (by
              intro i hi
              exact (Finset.mem_filter.mp hi).2)).trans (hD a ha)) (inv_nonneg.mpr hp.le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem intVariance_quarter_le_sum (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Finset ι) (H : ι → Set Ω) (hH : ∀ a, MeasurableSet (H a))
    {G : Set Ω} (hG : MeasurableSet G) (hprob : ENNReal.ofReal (1 / 2 : ℝ) ≤ P G)
    {k : ℝ} (hc : ∀ ω ∈ G, k / 2 ≤ ∑ a ∈ s, (H a).indicator (fun _ => (1 : ℝ)) ω)
    (hk : 0 ≤ k) : k / 4 ≤ ∑ a ∈ s, (P (H a)).toReal := by
  have hp := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P G)).mp hprob
  have hi (a : ι) : Integrable ((H a).indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator (hH a)
  calc
    k / 4 = k / 2 * (1 / 2) := by ring
    _ ≤ k / 2 * (P G).toReal := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ∫ ω, G.indicator (fun _ => k / 2) ω ∂P := by
      rw [integral_indicator_const _ hG, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ ∫ ω, ∑ a ∈ s, (H a).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      have hsum : Integrable (fun ω => ∑ a ∈ s, (H a).indicator (fun _ => (1 : ℝ)) ω) P := by
        convert integrable_finsetSum' s (fun a _ => hi a) using 1
        funext ω
        exact (Finset.sum_apply _ _ _).symm
      apply integral_mono ((integrable_const _).indicator hG) hsum
      intro ω
      by_cases hw : ω ∈ G
      · rw [indicator_of_mem hw]
        exact hc ω hw
      · rw [indicator_of_notMem hw]
        exact Finset.sum_nonneg fun a _ => indicator_nonneg (fun _ _ => zero_le_one) _
    _ = _ := by
      rw [integral_finsetSum s (fun a _ => hi a)]
      exact Finset.sum_congr rfl fun a _ => intVariance_indicator_integral P (hH a)

end FPPLattice
