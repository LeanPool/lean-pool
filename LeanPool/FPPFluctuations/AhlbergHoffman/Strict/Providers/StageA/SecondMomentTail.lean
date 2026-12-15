/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The second moment supplied by a polynomial tail

The layer-cake calculation, with its explicit constant. The estimate only needs the tail bound
above one; the contribution below one is at most one.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

/-- A tail `P(f > t) ≤ C t⁻q` for `t ≥ 1`, with `q > 2`, gives
`E[f²] ≤ 1 + 2 C / (q - 2)`. -/
theorem lintegral_sq_le_of_polynomial_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ≥0) (hf : Measurable f)
    (C : ℝ≥0∞) (q : ℝ) (hq : 2 < q)
    (htail : ∀ t : ℝ, 1 ≤ t →
      P {ω | t < (f ω : ℝ)} ≤ C * ENNReal.ofReal (t ^ (-q))) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ^ 2 ∂P ≤ 1 + 2 * C / ENNReal.ofReal (q - 2) := by
  have hcake : (∫⁻ ω, (f ω : ℝ≥0∞) ^ 2 ∂P) =
      2 * ∫⁻ t in Ioi (0 : ℝ), P {ω | t < (f ω : ℝ)} * ENNReal.ofReal t := by
    have h := lintegral_rpow_eq_lintegral_meas_lt_mul P
      (f := fun ω => (f ω : ℝ)) (ae_of_all _ fun ω => (f ω).coe_nonneg)
      hf.coe_nnreal_real.aemeasurable (by norm_num : (0 : ℝ) < 2)
    simpa only [Real.rpow_two, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one] using h
  have hlow : (∫⁻ t in Ioc (0 : ℝ) 1,
      P {ω | t < (f ω : ℝ)} * ENNReal.ofReal t) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    have hint : IntegrableOn (fun t : ℝ => t) (Ioc 0 1) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal t := by
        apply lintegral_mono
        intro t
        have hm : P {ω | t < (f ω : ℝ)} ≤ 1 := prob_le_one
        exact (mul_le_mul' hm le_rfl).trans_eq (one_mul _)
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint]
        · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
          norm_num
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          exact ht.1.le
  have hneg : 1 - q < -1 := by linarith only [hq]
  have hpower : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (1 - q))) =
      ENNReal.ofReal (1 / (q - 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt hneg (by norm_num : (0 : ℝ) < 1))]
    · rw [integral_Ioi_rpow_of_lt hneg (by norm_num : (0 : ℝ) < 1), Real.one_rpow]
      congr 1
      rw [show (1 - q) + 1 = -(q - 2) by ring]
      simp only [div_neg, neg_div, neg_neg]
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (zero_lt_one.trans ht).le _
  have hupp : (∫⁻ t in Ioi (1 : ℝ),
      P {ω | t < (f ω : ℝ)} * ENNReal.ofReal t) ≤
      C * ENNReal.ofReal (1 / (q - 2)) := by
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), C * ENNReal.ofReal (t ^ (1 - q)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        calc
          _ ≤ (C * ENNReal.ofReal (t ^ (-q))) * ENNReal.ofReal t :=
            mul_le_mul' (htail t ht.le) le_rfl
          _ = C * ENNReal.ofReal (t ^ (1 - q)) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
            congr 2
            calc
              t ^ (-q) * t = t ^ (-q) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = t ^ (-q + 1) := (Real.rpow_add (zero_lt_one.trans ht) _ _).symm
              _ = t ^ (1 - q) := by congr 1; ring
      _ = C * ENNReal.ofReal (1 / (q - 2)) := by
        have hm : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (1 - q))) := by fun_prop
        rw [lintegral_const_mul C hm, hpower]
  rw [hcake, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  calc
    _ ≤ 2 * (ENNReal.ofReal (1 / 2 : ℝ) + C * ENNReal.ofReal (1 / (q - 2))) :=
      mul_le_mul' le_rfl (add_le_add hlow hupp)
    _ = 1 + 2 * C / ENNReal.ofReal (q - 2) := by
      rw [mul_add, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_div_of_pos (sub_pos.mpr hq)]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, div_eq_mul_inv, one_mul,
        mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]

end AhlbergHoffman.Strict.Providers.StageA
