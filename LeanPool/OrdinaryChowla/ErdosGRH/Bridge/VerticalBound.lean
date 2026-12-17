/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Algebra.Order.Star.Real

/-!
# Real-variable integral estimates for the line `re s = 1/2 + δ`

With `T = X/h ≥ 1`, on each half-line: on `(0, T]` use `‖K‖ ≤ X^σ / max(1/2, t)` and
`log(M(t+5)) ≤ log(M(T+5)) =: L_M`, so the piece is at most `2 B L_M X^σ log(2T+1)`; on `(T, ∞)`
use `‖K‖ ≤ 2X^{σ+1}/(h(1/4 + t²)) ≤ 2 X^σ T / t²` and `log(M(t+5)) ≤ L_M + log(t/T)`, and
`∫_T^∞ (L + log(t/T))/t² dt = (L+1)/T` (an explicit antiderivative). Total, both halves:
`4 B X^σ (L_M log(2T+1) + L_M + 1) ≤ 20 B X^σ L_M log(T+5)`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace ErdosGRH

/-- `∫₀^T dt/(1/2 + t) = log(2T + 1)`. -/
theorem integral_inv_half_add {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, 1 / (1 / 2 + t) = Real.log (2 * T + 1) := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := T) (fun t : ℝ ↦ 1 / t) (1 / 2)
  rw [h, add_zero, integral_one_div_of_pos (by norm_num) (by linarith)]
  congr 1
  field_simp
  ring

/-- Antiderivative for the tail: `d/dt [-(L + log(t/T) + 1)/t] = (L + log(t/T))/t²`. -/
theorem hasDerivAt_tail {T L t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t)
      ((L + Real.log (t / T)) / t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / T) (1 / T) t := (hasDerivAt_id t).div_const T
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / T)) (1 / T / (t / T)) t :=
    h1.log (div_ne_zero ht.ne' hT.ne')
  have h3 : HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1)) (-(1 / T / (t / T))) t :=
    ((h2.const_add L).add_const 1).neg
  have h4 : HasDerivAt (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t)
      ((-(1 / T / (t / T)) * t - -(L + Real.log (t / T) + 1) * 1) / t ^ 2) t :=
    h3.div (hasDerivAt_id t) ht.ne'
  convert h4 using 1
  field_simp
  ring

theorem tendsto_tail {T L : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ -(L + Real.log (t / T) + 1) / t) atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun t : ℝ ↦ (L + 1 - Real.log T) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum := (hc.add hlog).neg
  rw [add_zero, neg_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.log_div ht.ne' hT.ne']
  field_simp
  ring

theorem tail_deriv_nonneg {T L t : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (ht : T ≤ t) :
    0 ≤ (L + Real.log (t / T)) / t ^ 2 := by
  have : 0 ≤ Real.log (t / T) := Real.log_nonneg (by rw [le_div_iff₀ hT]; linarith)
  positivity

/-- `∫_T^∞ (L + log(t/T))/t² dt = (L + 1)/T`. -/
theorem integral_tail_eq {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) :
    ∫ t in Ioi T, (L + Real.log (t / T)) / t ^ 2 = (L + 1) / T := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ ht ↦ hasDerivAt_tail hT (lt_of_lt_of_le hT ht))
    (fun _ ht ↦ tail_deriv_nonneg hT hL (le_of_lt ht)) (tendsto_tail hT)]
  rw [div_self hT.ne', Real.log_one]
  ring

theorem integrableOn_tail {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) :
    IntegrableOn (fun t ↦ (L + Real.log (t / T)) / t ^ 2) (Ioi T) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ ht ↦ hasDerivAt_tail hT (lt_of_lt_of_le hT ht))
    (fun _ ht ↦ tail_deriv_nonneg hT hL (le_of_lt ht)) (tendsto_tail hT)

/-- Pointwise domination of the contour-shift majorant by `(1 + |t|)^{-3/2}`. -/
theorem log_div_sq_le {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    0 ≤ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2) ∧
      Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2) ≤
        8 * (Real.log M + 6) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have ht0 := abs_nonneg t
  have hM0 : 0 < M := by linarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hden : 0 < 1 / 4 + t ^ 2 := by positivity
  have hpos : 1 ≤ M * (|t| + 5) := by nlinarith
  have hnum0 : 0 ≤ Real.log (M * (|t| + 5)) := Real.log_nonneg hpos
  refine ⟨div_nonneg hnum0 hden.le, ?_⟩
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  have hsqrt1 : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  -- the logarithm
  have hlog1 : Real.log (M * (|t| + 5)) = Real.log M + Real.log (|t| + 5) :=
    Real.log_mul hM0.ne' (by positivity)
  have hlog2 : Real.log (|t| + 5) ≤ (|t| + 5) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hlog3 : (|t| + 5) ^ (1 / 2 : ℝ) ≤ (5 * u) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by rw [hu]; linarith) (by norm_num)
  have hlog4 : (5 * u) ^ (1 / 2 : ℝ) ≤ 3 * u ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hu0.le]
    have : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h0 : 0 ≤ u ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hnum : Real.log (M * (|t| + 5)) ≤ (Real.log M + 6) * u ^ (1 / 2 : ℝ) := by
    rw [hlog1]
    have : Real.log M ≤ Real.log M * u ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hlogM hsqrt1
    nlinarith
  -- the denominator
  have hden2 : u ^ 2 ≤ 8 * (1 / 4 + t ^ 2) := by
    rw [hu]
    have : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  have hrpow : u ^ (1 / 2 : ℝ) / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hu0]
    norm_num
  calc Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)
      ≤ (Real.log M + 6) * u ^ (1 / 2 : ℝ) / (u ^ 2 / 8) := by
        apply div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
    _ = 8 * (Real.log M + 6) * (u ^ (1 / 2 : ℝ) / u ^ 2) := by
        field_simp
    _ = 8 * (Real.log M + 6) * u ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

/-- Domination for the contour shift. -/
theorem integrable_log_div_sq {M : ℝ} (hM : 1 ≤ M) :
    Integrable (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
  have hdom : Integrable (fun t : ℝ ↦ 8 * (Real.log M + 6) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num)).const_mul _
  refine hdom.mono' ?_ (Filter.Eventually.of_forall (fun t ↦ ?_))
  · have hc : Continuous (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) := by
      refine Continuous.div ?_ (by fun_prop) (fun t ↦ by positivity)
      refine Continuous.log (by fun_prop) (fun t ↦ ?_)
      have : 0 < M * (|t| + 5) := by have := abs_nonneg t; nlinarith
      exact this.ne'
    exact hc.aestronglyMeasurable
  · have h := log_div_sq_le hM t
    rw [Real.norm_of_nonneg h.1, Real.norm_eq_abs]
    exact h.2

/-- Decay for the horizontal sides. -/
theorem tendsto_log_div_sq {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (M * (|t| + 5)) / (1 / 4 + t ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + ‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) (cocompact ℝ) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp h1
  have h3 := h2.const_mul (8 * (Real.log M + 6))
  rw [mul_zero] at h3
  refine squeeze_zero (fun t ↦ (log_div_sq_le hM t).1) (fun t ↦ ?_) h3
  have h := (log_div_sq_le hM t).2
  rw [Real.norm_eq_abs]
  exact h

/-- One half-line. -/
theorem norm_setIntegral_Ioi_zero_le {G : ℝ → ℂ} {M X h σ B : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hhX : h ≤ X) (hB : 0 ≤ B)
    (hG : IntegrableOn G (Ioi 0))
    (h1 : ∀ t : ℝ, 0 < t → ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (X ^ σ / max (1 / 2) t))
    (h2 : ∀ t : ℝ, 0 < t →
      ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)))) :
    ‖∫ t in Ioi 0, G t‖ ≤ 2 * B * X ^ σ * (Real.log (M * (X / h + 5)) *
      Real.log (2 * (X / h) + 1) + Real.log (M * (X / h + 5)) + 1) := by
  set T : ℝ := X / h with hT_def
  have hX : 0 < X := lt_of_lt_of_le hh hhX
  have hT1 : 1 ≤ T := by rw [hT_def, le_div_iff₀ hh]; linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 < M := by linarith
  set LM : ℝ := Real.log (M * (T + 5)) with hLM
  have hLM0 : 0 ≤ LM := Real.log_nonneg (by nlinarith)
  have hXσ : 0 ≤ X ^ σ := by positivity
  -- split at T
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT0.le).symm
  have hG1 : IntegrableOn G (Ioc 0 T) := hG.mono_set Ioc_subset_Ioi_self
  have hG2 : IntegrableOn G (Ioi T) := hG.mono_set (Ioi_subset_Ioi hT0.le)
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hG1 hG2]
  -- middle piece
  have hmid : ‖∫ t in Ioc 0 T, G t‖ ≤ 2 * B * LM * X ^ σ * Real.log (2 * T + 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * B * LM * X ^ σ * (1 / (1 / 2 + t))) (Icc 0 T) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.div continuousOn_const
        (by fun_prop) (fun t ht ↦ ?_))
      have := ht.1
      positivity
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * B * LM * X ^ σ * (1 / (1 / 2 + t))) (Ioc 0 T) :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ‖∫ t in Ioc 0 T, G t‖ ≤ ∫ t in Ioc 0 T, 2 * B * LM * X ^ σ * (1 / (1 / 2 + t)) := by
          refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioc).2
            (Filter.Eventually.of_forall (fun t ht ↦ ?_)))
          have ht0 : 0 < t := ht.1
          have hLt : Real.log (M * (t + 5)) ≤ LM :=
            Real.log_le_log (by positivity) (by nlinarith [ht.2])
          have hLt0 : 0 ≤ Real.log (M * (t + 5)) := Real.log_nonneg (by nlinarith)
          have hmax : 1 / max (1 / 2) t ≤ 2 * (1 / (1 / 2 + t)) := by
            rw [div_le_iff₀ (by positivity)]
            have : 1 / 2 + t ≤ 2 * max (1 / 2) t := by
              have := le_max_left (1 / 2 : ℝ) t
              have := le_max_right (1 / 2 : ℝ) t
              linarith
            rw [show 2 * (1 / (1 / 2 + t)) * max (1 / 2) t = 2 * max (1 / 2) t / (1 / 2 + t) by
              ring]
            rw [le_div_iff₀ (by positivity)]
            linarith
          calc ‖G t‖ ≤ B * Real.log (M * (t + 5)) * (X ^ σ / max (1 / 2) t) := h1 t ht0
            _ = B * Real.log (M * (t + 5)) * X ^ σ * (1 / max (1 / 2) t) := by ring
            _ ≤ B * LM * X ^ σ * (2 * (1 / (1 / 2 + t))) := by gcongr
            _ = 2 * B * LM * X ^ σ * (1 / (1 / 2 + t)) := by ring
      _ = 2 * B * LM * X ^ σ * Real.log (2 * T + 1) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hT0.le,
            integral_inv_half_add hT0.le]
  -- tail piece
  have htail : ‖∫ t in Ioi T, G t‖ ≤ 2 * B * X ^ σ * (LM + 1) := by
    have hint : IntegrableOn (fun t : ℝ ↦ 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2))
        (Ioi T) := (integrableOn_tail hT0 hLM0).const_mul _
    calc ‖∫ t in Ioi T, G t‖
        ≤ ∫ t in Ioi T, 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2) := by
          refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2
            (Filter.Eventually.of_forall (fun t ht ↦ ?_)))
          have htT : T < t := ht
          have ht0 : 0 < t := by linarith
          have hLt0 : 0 ≤ Real.log (M * (t + 5)) := Real.log_nonneg (by nlinarith)
          have hLt : Real.log (M * (t + 5)) ≤ LM + Real.log (t / T) := by
            rw [hLM, ← Real.log_mul (by positivity) (by positivity)]
            apply Real.log_le_log (by positivity)
            rw [show M * (T + 5) * (t / T) = M * (t + 5 * t / T) by field_simp]
            have : 5 ≤ 5 * t / T := by rw [le_div_iff₀ hT0]; linarith
            nlinarith
          have hK : 2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)) ≤ 2 * X ^ σ * T / t ^ 2 := by
            rw [Real.rpow_add_one hX.ne', hT_def]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : t ^ 2 ≤ 1 / 4 + t ^ 2 := by linarith
            have hXσ' : 0 ≤ X ^ σ * X := by positivity
            calc 2 * (X ^ σ * X) * t ^ 2 ≤ 2 * (X ^ σ * X) * (1 / 4 + t ^ 2) := by gcongr
              _ = 2 * X ^ σ * (X / h) * (h * (1 / 4 + t ^ 2)) := by field_simp
          have hlogtT : 0 ≤ Real.log (t / T) :=
            Real.log_nonneg (by rw [le_div_iff₀ hT0]; linarith)
          calc ‖G t‖ ≤ B * Real.log (M * (t + 5)) *
                (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2))) := h2 t ht0
            _ ≤ B * (LM + Real.log (t / T)) * (2 * X ^ σ * T / t ^ 2) := by gcongr
            _ = 2 * B * X ^ σ * T * ((LM + Real.log (t / T)) / t ^ 2) := by ring
      _ = 2 * B * X ^ σ * (LM + 1) := by
          rw [integral_const_mul, integral_tail_eq hT0 hLM0]
          field_simp
  calc ‖(∫ t in Ioc 0 T, G t) + ∫ t in Ioi T, G t‖
      ≤ ‖∫ t in Ioc 0 T, G t‖ + ‖∫ t in Ioi T, G t‖ := norm_add_le _ _
    _ ≤ 2 * B * LM * X ^ σ * Real.log (2 * T + 1) + 2 * B * X ^ σ * (LM + 1) :=
      add_le_add hmid htail
    _ = 2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) := by ring

/-- The combined estimate on one vertical line, for any `F` dominated by
`B · log(M(|t|+5)) · min(kernel bounds)`. -/
theorem norm_integral_le_of_kernel_bound {F : ℝ → ℂ} {M X h σ B : ℝ}
    (hM : 1 ≤ M) (hh : 0 < h) (hhX : h ≤ X) (hB : 0 ≤ B)
    (hF : Integrable F)
    (h1 : ∀ t : ℝ, ‖F t‖ ≤ B * Real.log (M * (|t| + 5)) * (X ^ σ / max (1 / 2) |t|))
    (h2 : ∀ t : ℝ, ‖F t‖ ≤
      B * Real.log (M * (|t| + 5)) * (2 * X ^ (σ + 1) / (h * (1 / 4 + t ^ 2)))) :
    ‖∫ t : ℝ, F t‖ ≤ 20 * B * X ^ σ * Real.log (M * (X / h + 5)) * Real.log (X / h + 5) := by
  set T : ℝ := X / h with hT_def
  have hX : 0 < X := lt_of_lt_of_le hh hhX
  have hT1 : 1 ≤ T := by rw [hT_def, le_div_iff₀ hh]; linarith
  have hM0 : 0 < M := by linarith
  set LM : ℝ := Real.log (M * (T + 5)) with hLM
  set LT : ℝ := Real.log (T + 5) with hLT
  have hlog6 : 1 < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hLM1 : 1 ≤ LM := by
    have : Real.log 6 ≤ LM := Real.log_le_log (by norm_num) (by nlinarith)
    linarith
  have hLT1 : 1 ≤ LT := by
    have : Real.log 6 ≤ LT := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hXσ : 0 ≤ X ^ σ := by positivity
  -- the two half-lines
  have hpos := norm_setIntegral_Ioi_zero_le (G := F) hM hh hhX hB hF.integrableOn
    (fun t ht ↦ by have := h1 t; rwa [abs_of_pos ht] at this)
    (fun t ht ↦ by have := h2 t; rwa [abs_of_pos ht] at this)
  have hneg := norm_setIntegral_Ioi_zero_le (G := fun t ↦ F (-t)) hM hh hhX hB
    hF.comp_neg.integrableOn
    (fun t ht ↦ by have := h1 (-t); rwa [abs_neg, abs_of_pos ht] at this)
    (fun t ht ↦ by have := h2 (-t); rwa [abs_neg, abs_of_pos ht, neg_sq] at this)
  have hIic : ∫ t in Iic (0 : ℝ), F t = ∫ t in Ioi (0 : ℝ), F (-t) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hF, compl_Ioi, hIic]
  have hlog2T : Real.log (2 * T + 1) ≤ 2 * LT := by
    rw [hLT, ← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    norm_num
    nlinarith
  calc ‖(∫ t in Ioi 0, F t) + ∫ t in Ioi 0, F (-t)‖
      ≤ ‖∫ t in Ioi 0, F t‖ + ‖∫ t in Ioi 0, F (-t)‖ := norm_add_le _ _
    _ ≤ 2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) +
        2 * B * X ^ σ * (LM * Real.log (2 * T + 1) + LM + 1) := add_le_add hpos hneg
    _ = 4 * (B * X ^ σ) * (LM * Real.log (2 * T + 1) + LM + 1) := by ring
    _ ≤ 4 * (B * X ^ σ) * (LM * (2 * LT) + LM * LT + LM * LT) := by
        have hBX : 0 ≤ B * X ^ σ := mul_nonneg hB hXσ
        have hLMLT : LM ≤ LM * LT := le_mul_of_one_le_right (by linarith) hLT1
        have h1LT : 1 ≤ LM * LT := by nlinarith
        have : LM * Real.log (2 * T + 1) ≤ LM * (2 * LT) :=
          mul_le_mul_of_nonneg_left hlog2T (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 16 * B * X ^ σ * LM * LT := by ring
    _ ≤ 20 * B * X ^ σ * LM * LT := by
        have : 0 ≤ B * X ^ σ * LM * LT := by
          have := mul_nonneg hB hXσ
          have h3 : 0 ≤ LM := by linarith
          have h4 : 0 ≤ LT := by linarith
          positivity
        nlinarith

end ErdosGRH
