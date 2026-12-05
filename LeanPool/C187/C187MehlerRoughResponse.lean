/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerPositiveTimeContinuity
public import LeanPool.C187.C187MehlerRoughUniformBounds
public import LeanPool.C187.C187PassBResponseTimeWeight

/-! Absolute integrability and measurability of the printed signed rough
response. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

open Mehler ResponseTimeWeight

/-- The weighted signed Mehler derivative of the interaction at one time. -/
noncomputable def roughMehlerTimeIntegrand (ωx ωy δ : ℝ) (k : ℕ)
    (w : KatoPlane → ℝ) (t : ℝ) (a : KatoPlane) : ℝ :=
  weight ωx δ k t * ∫ p, signedMehlerJetPositive ωx ωy k t a p * w p

/-- The integral of the rough Mehler response over positive times. -/
noncomputable def roughMehlerResponse (ωx ωy δ : ℝ) (k : ℕ)
    (w : KatoPlane → ℝ) (a : KatoPlane) : ℝ :=
  ∫ t in Ioi (0 : ℝ), roughMehlerTimeIntegrand ωx ωy δ k w t a

theorem measurable_roughMehlerTimeIntegrand {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (δ : ℝ) (k : ℕ)
    {w : KatoPlane → ℝ} (hw : Measurable w) :
    Measurable (Function.uncurry (roughMehlerTimeIntegrand ωx ωy δ k w)) := by
  have hJ := measurable_signedMehlerJetPositive hx hy k
  have hF := (hJ.mul (hw.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν :=
      (volume : Measure KatoPlane)) |>.measurable
  have hW : Measurable (fun t => weight ωx δ k t) := by unfold weight scale; fun_prop
  exact (hW.comp measurable_fst).mul hF

theorem integrable_signedMehlerJet_mul {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (k : ℕ)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (a : KatoPlane) :
    Integrable (fun p => signedMehlerJetPositive ωx ωy k t a p * w p) := by
  obtain ⟨S, hS, A, hA, hEnv⟩ :=
    mehler_mixed_derivative_compact_gaussian_envelope k hx hy ht ‖a‖
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  have hM : Measurable (fun p => signedMehlerJetPositive ωx ωy k t a p * w p) :=
    ((measurable_signedMehlerJetPositive hx hy k).comp ((measurable_const (a := (t,a))).prodMk
        measurable_id)).mul hw
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_norm _).mpr
  have hG : Measurable (fun p : KatoPlane => relativeHeat S (-p) * ENNReal.ofReal |w p|) := by
    unfold relativeHeat
    fun_prop
  have hGbound : (∫⁻ p, relativeHeat S (-p) * ENNReal.ofReal |w p|) ≤ B := by
    simpa only [pairHeatAverage, zero_sub] using hHeat S le_rfl 0
  calc
    _ ≤ ∫⁻ p, A * (relativeHeat S (-p) * ENNReal.ofReal |w p|) := by
      refine lintegral_mono (fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
      simp only [signedMehlerJetPositive, ite_eq_left ht, signedMehlerJet]
      exact mul_le_mul_left (hEnv t le_rfl a p le_rfl) _
    _ ≤ A*B := by rw [lintegral_const_mul A hG]; exact mul_le_mul_right hGbound A
    _ < ∞ := ENNReal.mul_lt_top hA hB

theorem eNorm_roughMehlerTimeIntegrand_le {ωx ωy δ t : ℝ}
    (hx : 0 < ωx) (ht : 0 < t) (k : ℕ) (w : KatoPlane → ℝ) (a : KatoPlane) :
    ‖roughMehlerTimeIntegrand ωx ωy δ k w t a‖ₑ ≤
      absoluteMehlerResponseIntegrand ωx ωy δ k w t a := by
  have hW : 0 ≤ weight ωx δ k t := mul_nonneg (Real.exp_nonneg _) (pow_nonneg (scale_pos hx
      ht).le _)
  rw [roughMehlerTimeIntegrand, ← integral_const_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  apply lintegral_congr
  intro p
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg hW, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg hW (abs_nonneg _))]
  simp only [signedMehlerJetPositive, ite_eq_left ht, signedMehlerJet, weight]

theorem integrableOn_roughMehlerTimeIntegrand {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (a : KatoPlane) :
    IntegrableOn (fun t => roughMehlerTimeIntegrand ωx ωy δ k w t a) (Ioi (0 : ℝ)) := by
  have hM := (measurable_roughMehlerTimeIntegrand hx hy δ k hw).comp
    (measurable_id.prodMk (measurable_const (a := a)))
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  let F := fun t => absoluteMehlerResponseIntegrand ωx ωy δ k w t a
  have hPos (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ‖roughMehlerTimeIntegrand ωx ωy δ k w t a‖ₑ ≤ F t :=
    eNorm_roughMehlerTimeIntegrand_le hx ht k w a
  have hDilation : Tendsto (fun t : ℝ => 4*t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun t : ℝ => 4*t) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos (by norm_num : (0 : ℝ) < 4) ht
  obtain ⟨l, hl, hlf⟩ := ((show ∀ᶠ l : ℝ in 𝓝[>] (0 : ℝ), l ∈ Ioo (0 : ℝ) 1 from
      Ioo_mem_nhdsGT zero_lt_one).and
    ((hKato.comp hDilation).eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞)))).exists
  obtain ⟨C, hC, hShort⟩ := absoluteMehlerResponse_short_tail_le_kato k hk hx hy hδ.le
    (K := {a}) isCompact_singleton
  have hShort' : (∫⁻ t in Ioc 0 l, F t) < ∞ :=
    (hShort w hw l hl.2.le a rfl).trans_lt (ENNReal.mul_lt_top hC hlf)
  obtain ⟨S, hS, A, hA, hLong⟩ := absoluteMehlerResponse_long_tail_of_heat_bound k hx hy hδ hl.1
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  have hLong' : (∫⁻ t in Ioi l, F t) < ∞ :=
    (hLong w hw B (hHeat S le_rfl) l le_rfl a).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hB) ENNReal.ofReal_lt_top)
  unfold HasFiniteIntegral
  refine (setLIntegral_mono' measurableSet_Ioi hPos).trans_lt ?_
  rw [← Ioc_union_Ioi_eq_Ioi hl.1.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  exact ENNReal.add_lt_top.mpr ⟨hShort',hLong'⟩

end C187.PassB
