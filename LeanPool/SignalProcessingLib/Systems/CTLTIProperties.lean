/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.CTConvolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Properties of continuous-time LTI systems

For continuous-time convolution operators, time invariance holds
unconditionally. Young's `L¹` inequality and Fubini yield associativity for
bounded measurable inputs convolved with `L¹` impulse responses. Causality
corresponds to vanishing on negative times (with a converse for continuous
`L¹` impulse responses), and BIBO stability on measurable bounded inputs
is characterized by `L¹` integrability.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

section Helpers

private theorem integrable_add_right_iff' {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun u => f (u + t)) ↔ Integrable f :=
  ⟨fun h => by simpa using h.comp_add_right (-t), fun h => h.comp_add_right t⟩

private theorem integrable_sub_right_iff' {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun u => f (u - t)) ↔ Integrable f := by
  simpa only [sub_eq_add_neg] using integrable_add_right_iff' f (-t)

private theorem integrable_sub_left_iff' {F : Type*} [NormedAddCommGroup F]
    (f : ℝ → F) (t : ℝ) :
    Integrable (fun τ => f (t - τ)) ↔ Integrable f := by
  have he : (fun τ : ℝ => f (t - τ)) = fun τ => (fun u => f (u + t)) ((-1 : ℝ) * τ) := by
    funext τ
    congr 1
    ring
  rw [he, integrable_comp_mul_left_iff (fun u => f (u + t)) (by norm_num : (-1 : ℝ) ≠ 0),
    integrable_add_right_iff']

private theorem integral_sub_left_eq' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (t : ℝ) :
    (∫ τ : ℝ, f (t - τ)) = ∫ u : ℝ, f u := by
  have he : (fun τ : ℝ => f (t - τ)) = fun τ => (fun u => f (u + t)) ((-1 : ℝ) * τ) := by
    funext τ
    congr 1
    ring
  rw [he, Measure.integral_comp_mul_left (fun u => f (u + t)) (-1),
    integral_add_right_eq_self f t]
  simp

end Helpers

section Associativity

/-- Young's `L¹` inequality for continuous-time convolution. -/
theorem integrable_ctConv_norm {K : Type*} [RCLike K]
    {h₁ h₂ : CTSignal K} (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    (∀ᵐ t, HasCTConvAt h₁ h₂ t (ctConv h₁ h₂ t)) ∧
      Integrable (ctConv h₁ h₂) ∧
      ∫ t, ‖ctConv h₁ h₂ t‖ ≤ (∫ τ, ‖h₁ τ‖) * ∫ u, ‖h₂ u‖ := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => h₁ z.1 * h₂ (z.2 - z.1))
      (volume.prod volume) := by
    have h2 : AEStronglyMeasurable (fun z : ℝ × ℝ => h₂ (z.2 - z.1)) (volume.prod volume) :=
      (hh₂.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
        (measurePreserving_prod_sub volume volume).quasiMeasurePreserving
    exact hh₁.aestronglyMeasurable.comp_fst.mul h2
  have hprod : Integrable (fun z : ℝ × ℝ => h₁ z.1 * h₂ (z.2 - z.1)) (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun τ => ?_, ?_⟩
    · exact ((integrable_sub_right_iff' h₂ τ).mpr hh₂).const_mul (h₁ τ)
    · have hnorm_eq : (fun τ => ∫ t, ‖h₁ τ * h₂ (t - τ)‖) =
          fun τ => ‖h₁ τ‖ * ∫ u, ‖h₂ u‖ := by
        funext τ
        simp only [norm_mul, integral_const_mul]
        rw [integral_sub_right_eq_self (fun u => ‖h₂ u‖) τ]
      rw [hnorm_eq]
      exact hh₁.norm.mul_const _
  have hconv_ae : ∀ᵐ t, HasCTConvAt h₁ h₂ t (ctConv h₁ h₂ t) := by
    filter_upwards [hprod.prod_left_ae] with t ht
    exact ⟨ht, rfl⟩
  have hconv_int : Integrable (ctConv h₁ h₂) := hprod.integral_prod_right
  have hyoung : ∫ t, ‖ctConv h₁ h₂ t‖ ≤ (∫ τ, ‖h₁ τ‖) * ∫ u, ‖h₂ u‖ := by
    have h1 : Integrable (fun t => ∫ τ, ‖h₁ τ * h₂ (t - τ)‖) :=
      hprod.norm.integral_prod_right
    have hle : ∫ t, ‖ctConv h₁ h₂ t‖ ≤ ∫ t, ∫ τ, ‖h₁ τ * h₂ (t - τ)‖ := by
      refine integral_mono hconv_int.norm h1 fun t => ?_
      exact norm_integral_le_integral_norm _
    refine hle.trans_eq ?_
    rw [integral_integral_swap (f := fun t τ => ‖h₁ τ * h₂ (t - τ)‖) hprod.norm.swap]
    have hinner : (fun τ => ∫ t, ‖h₁ τ * h₂ (t - τ)‖) =
        fun τ => ‖h₁ τ‖ * ∫ u, ‖h₂ u‖ := by
      funext τ
      simp only [norm_mul, integral_const_mul]
      rw [integral_sub_right_eq_self (fun u => ‖h₂ u‖) τ]
    rw [hinner, integral_mul_const]
  exact ⟨hconv_ae, hconv_int, hyoung⟩

/-- Associativity of continuous convolution for bounded measurable input and `L¹` filters. -/
theorem ctConv_assoc_of_bounded_integrable {K : Type*} [RCLike K]
    {x h₁ h₂ : CTSignal K} {B : ℝ} (_hB : 0 ≤ B) (mx : AEStronglyMeasurable x volume)
    (hx : ∀ t, ‖x t‖ ≤ B) (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) :
    ctConv (ctConv x h₁) h₂ = ctConv x (ctConv h₁ h₂) := by
  have hx₁ := hasCTConv_of_bounded_integrable _hB mx hx hh₁
  funext t
  let F : ℝ × ℝ → K := fun z => x z.1 * h₁ (z.2 - z.1) * h₂ (t - z.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => h₁ (z.2 - z.1)) (volume.prod volume) :=
      (hh₁.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
        (measurePreserving_prod_sub volume volume).quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun z : ℝ × ℝ => h₂ (t - z.2)) (volume.prod volume) :=
      ((integrable_sub_left_iff' h₂ t).mpr hh₂).aestronglyMeasurable.comp_snd
    exact (mx.comp_fst.mul h1).mul h2
  have hF : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Eventually.of_forall fun z₂ => ?_, ?_⟩
    · exact ((hx₁.1 z₂).1).mul_const (h₂ (t - z₂))
    · have hdom : Integrable (fun z₂ => B * (∫ u, ‖h₁ u‖) * ‖h₂ (t - z₂)‖) :=
        ((integrable_sub_left_iff' h₂ t).mpr hh₂).norm.const_mul _
      have hmeas_int : AEStronglyMeasurable (fun z₂ => ∫ z₁, ‖F (z₁, z₂)‖) volume :=
        AEStronglyMeasurable.integral_prod_right' (hF_meas.norm.prod_swap)
      refine hdom.mono' hmeas_int (Eventually.of_forall fun z₂ => ?_)
      have hi₁ : Integrable (fun z₁ => B * ‖h₁ (z₂ - z₁)‖ * ‖h₂ (t - z₂)‖) :=
        (((integrable_sub_left_iff' h₁ z₂).mpr hh₁).norm.const_mul B).mul_const _
      have hi_norm : Integrable (fun z₁ => ‖F (z₁, z₂)‖) :=
        ((hx₁.1 z₂).1.mul_const (h₂ (t - z₂))).norm
      have hbound : ∫ z₁, ‖F (z₁, z₂)‖ ≤ ∫ z₁, B * ‖h₁ (z₂ - z₁)‖ * ‖h₂ (t - z₂)‖ := by
        refine integral_mono hi_norm hi₁ fun z₁ => ?_
        calc
          ‖x z₁ * h₁ (z₂ - z₁) * h₂ (t - z₂)‖
            ≤ ‖x z₁ * h₁ (z₂ - z₁)‖ * ‖h₂ (t - z₂)‖ := norm_mul_le _ _
          _ ≤ (‖x z₁‖ * ‖h₁ (z₂ - z₁)‖) * ‖h₂ (t - z₂)‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (B * ‖h₁ (z₂ - z₁)‖) * ‖h₂ (t - z₂)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hx z₁) (norm_nonneg _)) (norm_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine hbound.trans_eq ?_
      rw [integral_mul_const, integral_const_mul, integral_sub_left_eq' (fun u => ‖h₁ u‖) z₂]
  have hswap := integral_integral_swap (f := fun z₁ z₂ => F (z₁, z₂)) hF
  have hlhs : ctConv (ctConv x h₁) h₂ t = ∫ z₂, ∫ z₁, F (z₁, z₂) := by
    change (∫ z₂, (∫ z₁, x z₁ * h₁ (z₂ - z₁)) * h₂ (t - z₂)) = _
    refine integral_congr_ae (Eventually.of_forall fun z₂ => ?_)
    exact (integral_mul_const (h₂ (t - z₂)) (fun z₁ => x z₁ * h₁ (z₂ - z₁))).symm
  have hrhs : ctConv x (ctConv h₁ h₂) t = ∫ z₁, ∫ z₂, F (z₁, z₂) := by
    change (∫ z₁, x z₁ * ∫ u, h₁ u * h₂ (t - z₁ - u)) = _
    refine integral_congr_ae (Eventually.of_forall fun z₁ => ?_)
    have hshift : (∫ u, h₁ u * h₂ (t - z₁ - u)) =
        ∫ z₂, h₁ (z₂ - z₁) * h₂ (t - z₂) := by
      rw [← integral_sub_right_eq_self (fun u => h₁ u * h₂ (t - z₁ - u)) z₁]
      refine integral_congr_ae (Eventually.of_forall fun z₂ => ?_)
      simp [sub_sub, add_comm z₁]
    dsimp only
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z₂ => ?_)
    simp only [F, mul_assoc]
  rw [hlhs, hrhs, hswap]

end Associativity

section Properties

theorem timeInvariant_ctConvSystem {K : Type*} [NormedCommRing K] [NormedSpace ℝ K]
    (h : CTSignal K) : TimeInvariant (ctConvSystem h) := by
  intro d x
  funext t
  have he : (fun τ => shift d x τ * h (t - τ)) =
      fun τ => (fun u => x u * h (t - d - u)) (τ - d) := by
    funext τ
    simp only [shift, sub_sub_sub_cancel_right]
  change (∫ τ, shift d x τ * h (t - τ)) = ∫ u, x u * h (t - d - u)
  rw [he, integral_sub_right_eq_self (fun u => x u * h (t - d - u)) d]

theorem causal_ctConvSystem {K : Type*} [NormedCommRing K] [NormedSpace ℝ K]
    {h : CTSignal K} (hh : ∀ τ < 0, h τ = 0) :
    Causal (ctConvSystem h) := by
  intro x y t hxy
  have hfun : (fun τ => x τ * h (t - τ)) = fun τ => y τ * h (t - τ) := by
    funext τ
    by_cases hτ : τ ≤ t
    · rw [hxy τ hτ]
    · have hneg : t - τ < 0 := by linarith
      simp [hh (t - τ) hneg]
  simp only [ctConvSystem, ctConv, hfun]

theorem HasCTConv.zero_before {K : Type*} [NormedCommRing K] [NormedSpace ℝ K]
    {x h y : CTSignal K} (hx : ∀ τ < 0, x τ = 0) (hh : ∀ τ < 0, h τ = 0)
    (hy : HasCTConv x h y) {t : ℝ} (ht : t < 0) : y t = 0 :=
  (hy t).unique ((hasCTConvAt_of_causal hx hh t).1 ht)

/-- For continuous `L¹` impulse responses, causality forces `h(t) = 0` for `t < 0`. -/
theorem causal_ctConvSystem_converse {h : CTSignal ℝ}
    (hc_cont : Continuous h) (hi : Integrable h) (hc : Causal (ctConvSystem h)) :
    ∀ t < 0, h t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < |h t₀| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc_cont.continuousAt (|h t₀| / 2) hpos
  let ε : ℝ := min δ (-t₀ / 2)
  have hε : 0 < ε := lt_min hδ (by linarith)
  let I : Set ℝ := Set.Ioo (-t₀ - ε) (-t₀ + ε)
  let x : CTSignal ℝ := I.indicator (fun _ => 1)
  have hx_past : ∀ s ≤ 0, x s = (0 : CTSignal ℝ) s := by
    intro s hs
    have hlt : s < -t₀ - ε := by
      have : ε ≤ -t₀ / 2 := min_le_right _ _
      linarith
    simp [x, I, Set.mem_Ioo, not_lt.mpr hlt.le]
  have hconv0 : ctConv x h 0 = 0 := by
    have he := hc x 0 0 hx_past
    simpa [ctConvSystem, ctConv] using he
  have hfun : (fun τ => x τ * h (0 - τ)) = I.indicator (fun τ => h (-τ)) := by
    funext τ
    by_cases hτ : τ ∈ I <;> simp [x, Set.indicator, hτ]
  have hint_I : (∫ τ in I, h (-τ)) = 0 := by
    rw [← integral_indicator measurableSet_Ioo, ← hfun]
    exact hconv0
  have hint_on : IntegrableOn (fun τ => h (-τ)) I :=
    (hi.comp_neg).integrableOn
  have hI_pos : 0 < volume.real I := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    linarith
  have hnear : ∀ τ ∈ I, |h (-τ) - h t₀| < |h t₀| / 2 := by
    intro τ hτ
    simp only [I, Set.mem_Ioo] at hτ
    apply hball
    rw [Real.dist_eq, abs_lt]
    have hle : ε ≤ δ := min_le_left _ _
    constructor <;> linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos_val
  · have hbound : ∀ τ ∈ I, h (-τ) ≤ h t₀ / 2 := by
      intro τ hτ
      have h1 := (abs_lt.mp (hnear τ hτ)).2
      rw [abs_of_neg hneg] at h1
      linarith
    have hle := setIntegral_mono_on hint_on (integrableOn_const measure_Ioo_lt_top.ne)
      measurableSet_Ioo hbound
    rw [hint_I, setIntegral_const, smul_eq_mul] at hle
    have hprod_neg : volume.real I * (h t₀ / 2) < 0 := mul_neg_of_pos_of_neg hI_pos (by linarith)
    linarith
  · have hbound : ∀ τ ∈ I, h t₀ / 2 ≤ h (-τ) := by
      intro τ hτ
      have h1 := (abs_lt.mp (hnear τ hτ)).1
      rw [abs_of_pos hpos_val] at h1
      linarith
    have hle := setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hint_on
      measurableSet_Ioo hbound
    rw [hint_I, setIntegral_const, smul_eq_mul] at hle
    have hprod_pos : 0 < volume.real I * (h t₀ / 2) := mul_pos hI_pos (by linarith)
    linarith

end Properties

section Stability

theorem biboStable_ctConvSystem_measurable {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {h : CTSignal K} (hh : Integrable h) :
    ∀ x : CTSignal K, AEStronglyMeasurable x volume → AmplitudeBounded x →
      AmplitudeBounded (ctConvSystem h x) := by
  rintro x mx ⟨B, hB, hx⟩
  refine ⟨B * ∫ τ, ‖h τ‖, mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _),
    (hasCTConv_of_bounded_integrable hB mx hx hh).2⟩

/-- For measurable real impulse responses, existence of convolutions for all bounded
measurable inputs forces `L¹` integrability. -/
theorem integrable_of_hasCTConv_bounded {h : CTSignal ℝ} (mh : Measurable h)
    (H : ∀ x : CTSignal ℝ, Measurable x → AmplitudeBounded x → ∃ y, HasCTConv x h y) :
    Integrable h := by
  let s : Set ℝ := {τ | 0 ≤ h (-τ)}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (mh.comp measurable_neg)
  let x : CTSignal ℝ := fun τ => if τ ∈ s then 1 else -1
  have mx : Measurable x := Measurable.ite hs measurable_const measurable_const
  have hx : AmplitudeBounded x := ⟨1, zero_le_one, fun τ => by
    by_cases hτ : τ ∈ s <;> simp [x, hτ]⟩
  obtain ⟨y, hy⟩ := H x mx hx
  have hi := (hy 0).1
  have habs : (fun τ => x τ * h (0 - τ)) = fun τ => ‖h (-τ)‖ := by
    funext τ
    simp only [zero_sub]
    by_cases hτ : τ ∈ s
    · have h0 : 0 ≤ h (-τ) := hτ
      simp [x, hτ, Real.norm_eq_abs, abs_of_nonneg h0]
    · have hlt : h (-τ) < 0 := lt_of_not_ge hτ
      simp [x, hτ, Real.norm_eq_abs, abs_of_neg hlt]
  rw [habs] at hi
  exact (integrable_norm_iff mh.aestronglyMeasurable).mp (by simpa only [neg_neg] using hi.comp_neg)

theorem integrable_rightExponential_iff (a : ℝ) :
    Integrable (rightExponential a) ↔ 0 < a := by
  have hind : rightExponential a = (Set.Ici 0).indicator (fun t => Real.exp (-a * t)) := by
    funext t
    by_cases ht : 0 ≤ t <;> simp [rightExponential, Set.indicator, ht]
  constructor
  · intro hi
    by_contra! ha
    have hge : ∀ t ∈ Set.Icc 0 ((∫ τ, ‖rightExponential a τ‖) + 1),
        (1 : ℝ) ≤ rightExponential a t := by
      intro t ht
      simp only [Set.mem_Icc] at ht
      rw [rightExponential, ite_eq_left ht.1, Real.one_le_exp_iff]
      nlinarith
    let R : ℝ := (∫ τ, ‖rightExponential a τ‖) + 1
    have hR : 0 ≤ R := by positivity
    have hle : ∫ _t in Set.Icc 0 R, (1 : ℝ) ≤ ∫ t in Set.Icc 0 R, rightExponential a t := by
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        hi.integrableOn measurableSet_Icc hge
    have hbound : ∫ t in Set.Icc 0 R, rightExponential a t ≤ ∫ τ, ‖rightExponential a τ‖ := by
      refine (setIntegral_le_integral hi ?_).trans (integral_mono hi hi.norm fun _ => le_abs_self _)
      exact Eventually.of_forall fun τ => by
        by_cases hτ : 0 ≤ τ <;> simp [rightExponential, hτ, (Real.exp_pos _).le]
    rw [setIntegral_const, Real.volume_real_Icc_of_le hR, sub_zero, smul_eq_mul, mul_one] at hle
    dsimp only [R] at hle hbound
    linarith
  · intro ha
    rw [hind, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

theorem not_integrable_ctStep : ¬ Integrable ctStep := by
  intro hi
  let R : ℝ := (∫ t, ‖ctStep t‖) + 1
  have hR : 0 ≤ R := by positivity
  have hle : ∫ _t in Set.Icc 0 R, (1 : ℝ) ≤ ∫ t in Set.Icc 0 R, ctStep t := by
    refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      hi.integrableOn measurableSet_Icc fun t ht => ?_
    simp [ctStep, ht.1]
  have hbound : ∫ t in Set.Icc 0 R, ctStep t ≤ ∫ t, ‖ctStep t‖ := by
    have h1 : (fun t => ctStep t) ≤ fun t => ‖ctStep t‖ := fun t => le_abs_self _
    exact (setIntegral_le_integral hi
      (Eventually.of_forall fun t => by by_cases ht : 0 ≤ t <;> simp [ctStep, ht])).trans
      (integral_mono hi hi.norm h1)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hR, sub_zero, smul_eq_mul, mul_one] at hle
  dsimp only [R] at hle hbound
  linarith

end Stability

section StepResponse

theorem hasCTConv_ctStep_left {h : CTSignal ℝ} (hh : Integrable h) :
    HasCTConv ctStep h (fun t => ∫ τ in Set.Iic t, h τ) := by
  intro t
  have he : (fun u => ctStep u * h (t - u)) =
      fun u => (fun τ => (Set.Iic t).indicator h τ) (t - u) := by
    funext u
    by_cases hu : 0 ≤ u
    · simp [ctStep, Set.indicator, hu]
    · have hgt : t < t - u := by linarith
      simp [ctStep, Set.indicator, hu, not_le.mpr hgt]
  have hind_int : Integrable ((Set.Iic t).indicator h) :=
    (integrable_indicator_iff measurableSet_Iic).mpr hh.integrableOn
  rw [HasCTConvAt, he, integrable_sub_left_iff', integral_sub_left_eq',
    integral_indicator measurableSet_Iic]
  exact ⟨hind_int, rfl⟩

theorem hasDerivAt_ctStep_conv {h : CTSignal ℝ} (hh : Integrable h) (hc : Continuous h) (t : ℝ) :
    HasDerivAt (fun s => ∫ τ in Set.Iic s, h τ) (h t) t := by
  have hsplit (s : ℝ) : (∫ τ in Set.Iic s, h τ) =
      (∫ τ in Set.Iic 0, h τ) + ∫ τ in (0 : ℝ)..s, h τ := by
    rcases le_total 0 s with hs | hs
    · have hu : Set.Iic s = Set.Iic 0 ∪ Set.Ioc 0 s := by
        ext τ
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hτ => (le_or_gt τ 0).elim Or.inl fun h => Or.inr ⟨h, hτ⟩,
          fun hτ => hτ.elim (fun h1 => h1.trans hs) (fun h2 => h2.2)⟩
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 s) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.1.not_ge h1
      rw [intervalIntegral.integral_of_le hs, hu,
        setIntegral_union hdisj measurableSet_Ioc hh.integrableOn hh.integrableOn]
    · have hu : Set.Iic (0 : ℝ) = Set.Iic s ∪ Set.Ioc s 0 := by
        ext τ
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hτ => (le_or_gt τ s).elim Or.inl fun h => Or.inr ⟨h, hτ⟩,
          fun hτ => hτ.elim (fun h1 => h1.trans hs) (fun h2 => h2.2)⟩
      have hdisj : Disjoint (Set.Iic s) (Set.Ioc s 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.1.not_ge h1
      have heq : (∫ τ in Set.Iic (0 : ℝ), h τ) =
          (∫ τ in Set.Iic s, h τ) + ∫ τ in Set.Ioc s 0, h τ := by
        conv_lhs => rw [hu]
        exact setIntegral_union hdisj measurableSet_Ioc hh.integrableOn hh.integrableOn
      rw [intervalIntegral.integral_of_ge hs, heq]
      ring
  have hd : HasDerivAt (fun s => (∫ τ in Set.Iic 0, h τ) + ∫ τ in (0 : ℝ)..s, h τ) (h t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hsplit)

end StepResponse

end

end SignalProcessingLib
