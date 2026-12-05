/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughResponse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The literal Eq. (19) response is continuous for rough Kato potentials. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

open Mehler ResponseTimeWeight

attribute [local irreducible] signedMehlerJet signedMehlerJetPositive relativeHeat
    roughMehlerTimeIntegrand in
private theorem continuousOn_roughMehlerTail {ωx ωy δ l : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (hδ : 0 < δ) (hl : 0 < l) (k : ℕ) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {K : Set KatoPlane} (hK : IsCompact K) :
    ContinuousOn (fun a => ∫ t in Ioi l, roughMehlerTimeIntegrand ωx ωy δ k w t a) K := by
  obtain ⟨L, hL⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨S, hS, A, hA, hEnv⟩ :=
    mehler_mixed_derivative_compact_gaussian_envelope k hx hy hl L
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  let G (p : KatoPlane) : ℝ := (A * (relativeHeat S (-p) * ENNReal.ofReal |w p|)).toReal
  have hGme : Measurable (fun p : KatoPlane => A * (relativeHeat S (-p) * ENNReal.ofReal |w
      p|)) := by
    unfold relativeHeat
    fun_prop
  have hGf (p : KatoPlane) : A * (relativeHeat S (-p) * ENNReal.ofReal |w p|) ≠ ∞ :=
    ENNReal.mul_ne_top hA.ne (ENNReal.mul_ne_top (by unfold relativeHeat; exact
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hG₀ (p : KatoPlane) : 0 ≤ G p := ENNReal.toReal_nonneg
  have hGint : Integrable G := by
    refine ⟨hGme.ennreal_toReal.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hG₀ _), G, ENNReal.ofReal_toReal (hGf _)]
    rw [lintegral_const_mul A (by unfold relativeHeat; fun_prop)]
    have hh := hHeat S le_rfl 0
    simp only [pairHeatAverage, zero_sub] at hh
    exact (mul_le_mul_right hh A).trans_lt (ENNReal.mul_lt_top hA hB)
  let F (t : ℝ) (a p : KatoPlane) := signedMehlerJetPositive ωx ωy k t a p * w p
  have hF (t : ℝ) (a : KatoPlane) : Measurable (F t a) :=
    ((measurable_signedMehlerJetPositive hx hy k).comp
      ((measurable_const (a := (t,a))).prodMk measurable_id)).mul hw
  have hDom (t : ℝ) (ht : l < t) (a : KatoPlane) (ha : a ∈ K) (p : KatoPlane) :
      ‖F t a p‖ ≤ G p := by
    have ht₀ := hl.trans ht
    have h := hEnv t ht.le a p (hL (mem_image_of_mem norm ha))
    have hb : ENNReal.ofReal ‖F t a p‖ ≤ A * (relativeHeat S (-p) * ENNReal.ofReal |w p|) := by
      simp only [F, signedMehlerJetPositive, ite_eq_left ht₀, signedMehlerJet,
          Real.norm_eq_abs, abs_mul]
      rw [ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
      exact mul_le_mul_left h _
    have hReal := ENNReal.toReal_mono (hGf p) hb
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hReal
  have hSpatial (t : ℝ) (ht : l < t) :
      ContinuousOn (fun a => ∫ p, F t a p) K := by
    intro a ha
    have ht₀ := hl.trans ht
    apply tendsto_integral_filter_of_dominated_convergence G
    · exact Eventually.of_forall (fun a' => (hF t a').aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin (s := K)] with a' ha'
      exact ae_of_all _ (hDom t ht a' ha')
    · exact hGint
    · refine ae_of_all _ fun p => ?_
      have hJ := continuousOn_signedMehlerJet hx hy k
      have hEmb : Continuous (fun a' : KatoPlane => ((t,a'),p)) :=
        (continuous_const.prodMk continuous_id).prodMk continuous_const
      have hSub : MapsTo (fun a' : KatoPlane => ((t,a'),p)) K
          {q : (ℝ × KatoPlane) × KatoPlane | 0 < q.1.1} := fun _ _ => ht₀
      have hC : ContinuousOn (fun a' : KatoPlane => signedMehlerJet ωx ωy k t a' p) K :=
        hJ.comp hEmb.continuousOn hSub
      simpa only [F, signedMehlerJetPositive, ite_eq_left ht₀] using
        ((hC a ha).tendsto.mul (tendsto_const_nhds (x := w p)))
  have hBound (t : ℝ) (ht : l < t) (a : KatoPlane) (ha : a ∈ K) :
      ‖roughMehlerTimeIntegrand ωx ωy δ k w t a‖ ≤
        Real.exp (-δ*t) * (((2*ωx)⁻¹^k) * ∫ p, G p) := by
    have ht₀ := hl.trans ht
    have hSc : scale ωx t ≤ (2*ωx)⁻¹ := by
      unfold scale
      rw [← one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) (by positivity)
    have hWG : 0 ≤ ∫ p, G p := integral_nonneg hG₀
    have hW : 0 ≤ weight ωx δ k t :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg (scale_pos hx ht₀).le _)
    rw [roughMehlerTimeIntegrand, norm_mul, Real.norm_eq_abs (weight _ _ _ _), abs_of_nonneg hW]
    calc
      _ ≤ weight ωx δ k t * ∫ p, G p :=
        mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hGint (ae_of_all _ (hDom t ht a
            ha))) hW
      _ ≤ _ := by
        simp only [weight, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (scale_pos hx ht₀).le hSc _) hWG) (Real.exp_nonneg _)
  intro a ha
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp (-δ*t) * (((2*ωx)⁻¹^k) * ∫ p, G p))
  · have hM := measurable_roughMehlerTimeIntegrand hx hy δ k hw
    exact Eventually.of_forall (fun b => (hM.comp
      (measurable_id.prodMk (measurable_const (a := b)))).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin (s := K)] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hBound t ht b hb
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) l).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := ((hSpatial t ht) a ha).tendsto.const_mul (weight ωx δ k t)
    simpa only [F, roughMehlerTimeIntegrand] using h

theorem continuous_roughMehlerResponse {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Continuous (roughMehlerResponse ωx ωy δ k w) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let K := closedBall a 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let p := roughMehlerTimeIntegrand ωx ωy δ k w
  let U (l : ℝ) (b : KatoPlane) := ∫ t in Ioi l, p t b
  have hShort := tendsto_uniform_absolute_response_short_time hw hKato k hk hx hy hδ.le hK
  have hApprox : TendstoUniformlyOn U (roughMehlerResponse ωx ωy δ k w) (𝓝[>] (0 : ℝ)) K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have he : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hShort.eventually (Iio_mem_nhds
        he)] with l hl hl'
    intro b hb
    have hInt := integrableOn_roughMehlerTimeIntegrand hx hy hδ k hk hw hKato b
    have hE : roughMehlerResponse ωx ωy δ k w b = (∫ t in Ioc 0 l, p t b) + U l b := by
      unfold roughMehlerResponse U
      rw [← Ioc_union_Ioi_eq_Ioi hl.le]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hInt.mono_set (fun _ ht => ht.1)) (hInt.mono_set (Ioi_subset_Ioi hl.le))
    rw [Real.dist_eq, hE, add_sub_cancel_right]
    have hVal : ENNReal.ofReal |∫ t in Ioc 0 l, p t b| <
        ENNReal.ofReal ε := by
      rw [← Real.eNorm_eq_ofReal_abs]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_lt ?_
      refine (setLIntegral_mono' measurableSet_Ioc
        (fun t ht => eNorm_roughMehlerTimeIntegrand_le hx ht.1 k w b)).trans_lt ?_
      exact (le_iSup (fun a : K => ∫⁻ t in Ioc 0 l,
        absoluteMehlerResponseIntegrand ωx ωy δ k w t a) ⟨b,hb⟩).trans_lt hl'
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hVal
  have hCont : ContinuousOn (roughMehlerResponse ωx ωy δ k w) K :=
    hApprox.continuousOn ((show ∀ᶠ l : ℝ in 𝓝[>] (0 : ℝ), 0 < l from self_mem_nhdsWithin).mono
      (fun l hl => continuousOn_roughMehlerTail hx hy hδ hl k hw hKato hK)).frequently
  exact hCont.continuousAt (closedBall_mem_nhds a zero_lt_one)

end C187.PassB
