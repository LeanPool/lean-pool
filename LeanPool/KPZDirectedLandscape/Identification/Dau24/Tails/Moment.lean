/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Gaussian tails give square-exponential moments

If `P(M > m) ≤ K e^{-d m²}` for all `m > 0`, then `E e^{(d/2) M²} < ∞` (layer cake: the variable
`e^{(d/2) M²}` has tail at most `K r^{-2}` for `r > 1`). Used for Dau24 Corollary 3.6 in the
simplified form of DAU24-PLAN §2.6 (N6). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.Dau24.Tails

/-- A nonnegative variable with tail `≤ K r⁻²` for `r > 1` has finite mean. -/
theorem lintegral_lt_top_of_tail_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {K : ℝ}
    (htail : ∀ r : ℝ, 1 < r → P {ω | r < Z ω} ≤ ENNReal.ofReal (K * r ^ (-2 : ℝ))) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P < ∞ := by
  rw [lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall hZ0) hZ.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · calc ∫⁻ r in Ioc (0 : ℝ) 1, P {ω | r < Z ω} ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 1 :=
          lintegral_mono fun _ => prob_le_one
      _ < ∞ := by simp
  · have hint : IntegrableOn (fun r : ℝ => K * r ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul K
    exact (setLIntegral_mono' measurableSet_Ioi fun r hr => htail r hr).trans_lt
      hint.lintegral_lt_top

/-- **Gaussian tail to square-exponential moment.** -/
theorem lintegral_exp_sq_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : Measurable M) (hM0 : ∀ ω, 0 ≤ M ω) {K d : ℝ}
    (hd : 0 < d)
    (htail : ∀ m : ℝ, 0 < m → P {ω | m < M ω} ≤ ENNReal.ofReal (K * Real.exp (-(d * m ^ 2)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (d / 2 * M ω ^ 2)) ∂P < ∞ := by
  refine lintegral_lt_top_of_tail_sq (K := K)
    (Real.measurable_exp.comp ((hM.pow_const 2).const_mul _)) (fun ω => (Real.exp_pos _).le) ?_
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog : 0 < Real.log r := Real.log_pos hr
  set m := Real.sqrt (2 * Real.log r / d)
  have hmpos : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hmsq : m ^ 2 = 2 * Real.log r / d := Real.sq_sqrt (by positivity)
  have hsub : {ω | r < Real.exp (d / 2 * M ω ^ 2)} ⊆ {ω | m < M ω} := by
    intro ω hω
    have h1 : Real.log r < d / 2 * M ω ^ 2 := (Real.log_lt_iff_lt_exp hr0).2 hω
    have h2 : m ^ 2 < M ω ^ 2 := by
      rw [hmsq, div_lt_iff₀ hd]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (hM0 ω) h2
  refine (measure_mono hsub).trans ((htail m hmpos).trans (le_of_eq ?_))
  congr 2
  rw [hmsq, Real.rpow_def_of_pos hr0]
  congr 1
  field_simp

end KPZIdentification.Dau24.Tails

end
