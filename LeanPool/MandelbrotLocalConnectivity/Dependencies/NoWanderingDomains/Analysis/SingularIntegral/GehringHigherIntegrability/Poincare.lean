/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.GehringHigherIntegrability.Sobolev

/-!
# Gehring self-improvement: the `(1,1)`-Poincaré inequality on a ball

The `(1,1)`-Poincaré inequality `poincare_one_one_ball` for the `W^{1,2}` primitive — the
analytic heart of the Sobolev–Poincaré node N1.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ENNReal NNReal Topology Real Pointwise

namespace NoWanderingDomains

/-! ## (1,1)-Poincaré on a ball for the `W^{1,2}` primitive -/
section

open Metric

private lemma affine_ball_integral_le {B : Set ℂ} (hBmeas : MeasurableSet B) (hconv : Convex ℝ B)
    {g : ℂ → ℝ≥0∞} (hgmeas : Measurable g) :
    ∀ (z : ℂ), z ∈ B → ∀ (t : ℝ), 0 < 1 - t → t ∈ Set.Icc (0 : ℝ) 1 →
    ∫⁻ w in B, g ((1 - t) • w + t • z) ∂volume ≤
      ENNReal.ofReal ((1 - t) ^ 2)⁻¹ * (∫⁻ y in B, g y ∂volume) := by
  intro z hz t ht0 ht1
  rw [← lintegral_indicator hBmeas]
  have hmono : ∀ w : ℂ, B.indicator (fun w => g ((1 - t) • w + t • z)) w ≤
      (fun w => B.indicator g ((1 - t) • w + t • z)) w := by
    intro w
    by_cases hw : w ∈ B
    · simp only []
      have hin : (1 - t) • w + t • z ∈ B := by
        have := hconv hw hz (by linarith [ht1.1] : (0 : ℝ) ≤ 1 - t) ht1.1 (by ring)
        simpa using this
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hin]
    · simp only []; rw [Set.indicator_of_notMem hw]; exact zero_le
  refine (lintegral_mono hmono).trans_eq ?_
  set h : ℂ → ℝ≥0∞ := B.indicator g with hh
  have hhmeas : Measurable h := hgmeas.indicator hBmeas
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hmap : Measure.map (fun w : ℂ => (1 - t) • w) volume
      = ENNReal.ofReal (|((1 - t) ^ (Module.finrank ℝ ℂ))⁻¹|) • (volume : Measure ℂ) :=
    Measure.map_addHaar_smul volume ht0.ne'
  have hfmeas : Measurable (fun y : ℂ => h (y + t • z)) := hhmeas.comp (by fun_prop)
  have hgmm : Measurable (fun w : ℂ => (1 - t) • w) := by fun_prop
  calc ∫⁻ w, h ((1 - t) • w + t • z) ∂volume
      = ∫⁻ w, (fun y => h (y + t • z)) ((fun w : ℂ => (1 - t) • w) w) ∂volume := rfl
    _ = ∫⁻ w, (fun y => h (y + t • z)) w ∂(Measure.map (fun w : ℂ => (1 - t) • w) volume) :=
        (lintegral_map hfmeas hgmm).symm
    _ = ENNReal.ofReal (|((1 - t) ^ (Module.finrank ℝ ℂ))⁻¹|)
          * ∫⁻ w, h (w + t • z) ∂volume := by rw [hmap, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((1 - t) ^ 2)⁻¹ * ∫⁻ y, h y ∂volume := by
        rw [lintegral_add_right_eq_self h (t • z), hfr, abs_of_nonneg (by positivity)]
    _ = ENNReal.ofReal ((1 - t) ^ 2)⁻¹ * (∫⁻ y in B, g y ∂volume) := by
        rw [lintegral_indicator hBmeas]

private lemma segment_kernel_integral_le {B : Set ℂ} (hBmeas : MeasurableSet B)
    (hconv : Convex ℝ B) {g : ℂ → ℝ≥0∞} (hgmeas : Measurable g) :
    (∫⁻ z in B, ∫⁻ w in B,
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, g (w + t • (z - w)) ∂volume) ∂volume ∂volume)
        ≤ 4 * volume B * (∫⁻ y in B, g y ∂volume) := by
  set G := ∫⁻ y in B, g y ∂volume with hG
  set T := ∫⁻ z in B, ∫⁻ w in B,
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, g (w + t • (z - w)) ∂volume) ∂volume ∂volume with hT
  have subW := affine_ball_integral_le hBmeas hconv hgmeas
  have subZ (w : ℂ) (hw : w ∈ B) (t : ℝ) (ht0 : 0 < t) (ht1 : t ∈ Set.Icc (0 : ℝ) 1) :
      ∫⁻ z in B, g ((1 - t) • w + t • z) ∂volume ≤ ENNReal.ofReal (t ^ 2)⁻¹ * G := by
    have ht : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
    have h := subW w hw (1 - t) (by rwa [sub_sub_cancel]) ht
    simpa only [sub_sub_cancel, add_comm] using h
  -- T ≤ 4 * (vol B) * G.
  -- rewrite g(w+t(z-w)) = g((1-t)•w + t•z).
  have hrw : ∀ (z w : ℂ) (t : ℝ), g (w + t • (z - w)) = g ((1 - t) • w + t • z) := by
    intro z w t; congr 1; module
  -- T₁ over Ioc 0 (1/2): bound via swap (w ↔ t) and subW.
  have hT1 : (∫⁻ z in B, ∫⁻ w in B,
        (∫⁻ t in Set.Ioc (0 : ℝ) (1/2), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
      ≤ 2 * G * volume B := by
    have hmeasJ : Measurable (fun q : ℂ × ℝ => g ((1 - q.2) • q.1 + q.2 • (0 : ℂ))) := by
      apply hgmeas.comp
      have heq : (fun q : ℂ × ℝ => (1 - q.2) • q.1 + q.2 • (0 : ℂ))
          = fun q : ℂ × ℝ => ((1 - q.2 : ℝ) : ℂ) * q.1 := by
        funext q; rw [Complex.real_smul]; simp
      rw [heq]; fun_prop
    have hinner : ∀ z ∈ B, (∫⁻ w in B,
        (∫⁻ t in Set.Ioc (0 : ℝ) (1/2), g ((1 - t) • w + t • z) ∂volume) ∂volume) ≤ 2 * G := by
      intro z hz
      have hJz : Measurable (fun q : ℂ × ℝ => g ((1 - q.2) • q.1 + q.2 • z)) := by
        apply hgmeas.comp
        have heq : (fun q : ℂ × ℝ => (1 - q.2) • q.1 + q.2 • z)
            = fun q : ℂ × ℝ => ((1 - q.2 : ℝ) : ℂ) * q.1 + ((q.2 : ℝ) : ℂ) * z := by
          funext q; rw [Complex.real_smul, Complex.real_smul]
        rw [heq]; fun_prop
      have hswap : (∫⁻ w in B, (∫⁻ t in Set.Ioc (0 : ℝ) (1/2),
            g ((1 - t) • w + t • z) ∂volume) ∂volume)
          = ∫⁻ t in Set.Ioc (0 : ℝ) (1/2),
              (∫⁻ w in B, g ((1 - t) • w + t • z) ∂volume) ∂volume := by
        rw [lintegral_lintegral_swap]
        exact (hJz.aemeasurable.comp_measurable
          (by fun_prop : Measurable (fun p : ℂ × ℝ => ((p.1, p.2) : ℂ × ℝ))))
      rw [hswap]
      calc ∫⁻ t in Set.Ioc (0 : ℝ) (1/2), (∫⁻ w in B, g ((1 - t) • w + t • z) ∂volume) ∂volume
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (1/2), ENNReal.ofReal 4 * G ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Filter.Eventually.of_forall (fun t ht => ?_)
            simp only [Set.mem_Ioc] at ht
            have ht0 : 0 < 1 - t := by linarith [ht.2]
            have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
            refine le_trans (subW z hz t ht0 htIcc) ?_
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_refl _)
            have hb : (1/2 : ℝ) ≤ 1 - t := by linarith [ht.2]
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            nlinarith [hb]
        _ = ENNReal.ofReal 4 * G * volume (Set.Ioc (0 : ℝ) (1/2)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = 2 * G := by
            rw [Real.volume_Ioc, show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num,
              show ENNReal.ofReal ((1 : ℝ)/2 - 0) = (1/2 : ℝ≥0∞) by
                rw [show (1 : ℝ)/2 - 0 = (2 : ℝ)⁻¹ by norm_num,
                  ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
              mul_right_comm, show (4 : ℝ≥0∞) * (1/2) = 2 from by
                rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num, mul_assoc,
                  ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]]
    calc (∫⁻ z in B, ∫⁻ w in B,
            (∫⁻ t in Set.Ioc (0 : ℝ) (1/2), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
        ≤ ∫⁻ z in B, 2 * G ∂volume := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' hBmeas]
          exact Filter.Eventually.of_forall hinner
      _ = 2 * G * volume B := by rw [lintegral_const, Measure.restrict_apply_univ]
  -- T₂ over Ioc (1/2) 1: bound via swap (z ↔ t) and subZ.
  have hT2 : (∫⁻ z in B, ∫⁻ w in B,
        (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
      ≤ 2 * G * volume B := by
    -- swap z and w outermost first (Tonelli), then proceed symmetrically.
    have hswapOuter : (∫⁻ z in B, ∫⁻ w in B,
          (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
        = (∫⁻ w in B, ∫⁻ z in B,
          (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume) := by
      have hf : Measurable (Function.uncurry (fun z w : ℂ => ∫⁻ t in Set.Ioc (1/2) (1 : ℝ),
          g ((1 - t) • w + t • z) ∂volume)) := by
        have hf2 : Measurable (fun q : (ℂ × ℂ) × ℝ => g ((1 - q.2) • q.1.2 + q.2 • q.1.1)) := by
          apply hgmeas.comp
          have heq : (fun q : (ℂ × ℂ) × ℝ => (1 - q.2) • q.1.2 + q.2 • q.1.1)
              = fun q : (ℂ × ℂ) × ℝ => ((1 - q.2 : ℝ) : ℂ) * q.1.2 + ((q.2 : ℝ) : ℂ) * q.1.1 := by
            funext q; rw [Complex.real_smul, Complex.real_smul]
          rw [heq]; fun_prop
        exact hf2.lintegral_prod_right'
      exact lintegral_lintegral_swap hf.aemeasurable
    rw [hswapOuter]
    have hinner : ∀ w ∈ B, (∫⁻ z in B,
        (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume) ≤ 2 * G := by
      intro w hw
      have hJw : Measurable (fun q : ℂ × ℝ => g ((1 - q.2) • w + q.2 • q.1)) := by
        apply hgmeas.comp
        have heq : (fun q : ℂ × ℝ => (1 - q.2) • w + q.2 • q.1)
            = fun q : ℂ × ℝ => ((1 - q.2 : ℝ) : ℂ) * w + ((q.2 : ℝ) : ℂ) * q.1 := by
          funext q; rw [Complex.real_smul, Complex.real_smul]
        rw [heq]; fun_prop
      have hswap : (∫⁻ z in B, (∫⁻ t in Set.Ioc (1/2) (1 : ℝ),
            g ((1 - t) • w + t • z) ∂volume) ∂volume)
          = ∫⁻ t in Set.Ioc (1/2) (1 : ℝ),
              (∫⁻ z in B, g ((1 - t) • w + t • z) ∂volume) ∂volume := by
        rw [lintegral_lintegral_swap]
        exact (hJw.aemeasurable.comp_measurable
          (by fun_prop : Measurable (fun p : ℂ × ℝ => ((p.1, p.2) : ℂ × ℝ))))
      rw [hswap]
      calc ∫⁻ t in Set.Ioc (1/2) (1 : ℝ), (∫⁻ z in B, g ((1 - t) • w + t • z) ∂volume) ∂volume
          ≤ ∫⁻ t in Set.Ioc (1/2) (1 : ℝ), ENNReal.ofReal 4 * G ∂volume := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Filter.Eventually.of_forall (fun t ht => ?_)
            simp only [Set.mem_Ioc] at ht
            have ht0 : 0 < t := by linarith [ht.1]
            have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2⟩
            refine le_trans (subZ w hw t ht0 htIcc) ?_
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_refl _)
            have hb : (1/2 : ℝ) ≤ t := by linarith [ht.1]
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            nlinarith [hb]
        _ = ENNReal.ofReal 4 * G * volume (Set.Ioc (1/2) (1 : ℝ)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = 2 * G := by
            rw [Real.volume_Ioc, show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num,
              show ENNReal.ofReal ((1 : ℝ) - 1/2) = (1/2 : ℝ≥0∞) by
                rw [show (1 : ℝ) - 1/2 = (2 : ℝ)⁻¹ by norm_num,
                  ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
              mul_right_comm, show (4 : ℝ≥0∞) * (1/2) = 2 from by
                rw [one_div, show (4 : ℝ≥0∞) = 2 * 2 from by norm_num, mul_assoc,
                  ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]]
    calc (∫⁻ w in B, ∫⁻ z in B,
            (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
        ≤ ∫⁻ w in B, 2 * G ∂volume := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' hBmeas]
          exact Filter.Eventually.of_forall hinner
      _ = 2 * G * volume B := by rw [lintegral_const, Measure.restrict_apply_univ]
  -- assemble T ≤ 4 vol B G via the t-split.
  have hT4 : T ≤ 4 * volume B * G := by
    have hTconv : T = ∫⁻ z in B, ∫⁻ w in B,
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume := by
      rw [hT]; simp only [hrw]
    rw [hTconv]
    have hsplit : ∀ z w : ℂ,
        (∫⁻ t in Set.Ioc (0 : ℝ) 1, g ((1 - t) • w + t • z) ∂volume)
          = (∫⁻ t in Set.Ioc (0 : ℝ) (1/2), g ((1 - t) • w + t • z) ∂volume)
            + (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) := by
      intro z w
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1/2)) (Set.Ioc (1/2) 1) := by
        simp only [Set.disjoint_left]
        intro a h1 h2
        simp only [Set.mem_Ioc] at h1 h2
        linarith [h1.2, h2.1]
      rw [← lintegral_union measurableSet_Ioc hdisj,
        Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
    have hTeq : (∫⁻ z in B, ∫⁻ w in B,
          (∫⁻ t in Set.Ioc (0 : ℝ) 1, g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
        = (∫⁻ z in B, ∫⁻ w in B,
          (∫⁻ t in Set.Ioc (0 : ℝ) (1/2), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume)
        + (∫⁻ z in B, ∫⁻ w in B,
          (∫⁻ t in Set.Ioc (1/2) (1 : ℝ), g ((1 - t) • w + t • z) ∂volume) ∂volume ∂volume) := by
      have hmeasA : Measurable (fun z : ℂ => ∫⁻ w in B, ∫⁻ t in Set.Ioc (0 : ℝ) (1/2),
          g ((1 - t) • w + t • z) ∂volume ∂volume) := by
        have hf2 : Measurable (fun q : (ℂ × ℂ) × ℝ => g ((1 - q.2) • q.1.2 + q.2 • q.1.1)) := by
          apply hgmeas.comp
          have heq : (fun q : (ℂ × ℂ) × ℝ => (1 - q.2) • q.1.2 + q.2 • q.1.1)
              = fun q : (ℂ × ℂ) × ℝ => ((1 - q.2 : ℝ) : ℂ) * q.1.2 + ((q.2 : ℝ) : ℂ) * q.1.1 := by
            funext q; rw [Complex.real_smul, Complex.real_smul]
          rw [heq]; fun_prop
        have hf3 : Measurable (fun p : ℂ × ℂ => ∫⁻ t in Set.Ioc (0 : ℝ) (1/2),
            g ((1 - t) • p.2 + t • p.1) ∂volume) := hf2.lintegral_prod_right'
        exact hf3.lintegral_prod_right'
      rw [← lintegral_add_left' hmeasA.aemeasurable.restrict]
      refine lintegral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
      have hmeasAw : Measurable (fun w : ℂ => ∫⁻ t in Set.Ioc (0 : ℝ) (1/2),
          g ((1 - t) • w + t • z) ∂volume) := by
        have hf2 : Measurable (fun q : ℂ × ℝ => g ((1 - q.2) • q.1 + q.2 • z)) := by
          apply hgmeas.comp
          have heq : (fun q : ℂ × ℝ => (1 - q.2) • q.1 + q.2 • z)
              = fun q : ℂ × ℝ => ((1 - q.2 : ℝ) : ℂ) * q.1 + ((q.2 : ℝ) : ℂ) * z := by
            funext q; rw [Complex.real_smul, Complex.real_smul]
          rw [heq]; fun_prop
        exact hf2.lintegral_prod_right'
      simp only []
      rw [← lintegral_add_left' hmeasAw.aemeasurable.restrict]
      refine lintegral_congr_ae (Filter.Eventually.of_forall (fun w => ?_))
      exact hsplit z w
    rw [hTeq]
    calc _ ≤ 2 * G * volume B + 2 * G * volume B := add_le_add hT1 hT2
      _ = 4 * volume B * G := by ring
  exact hT4

private lemma poincare_smooth_ball : ∀ (u : ℂ → ℂ), ContDiff ℝ 1 u → ∀ (x : ℂ) (r : ℝ), 0 < r →
    ∫⁻ z in ball x r, (‖u z - (⨍ w in ball x r, u w ∂volume)‖ₑ) ∂volume ≤
      ENNReal.ofReal (8 * r) * ∫⁻ y in ball x r, ‖fderiv ℝ u y‖ₑ ∂volume := by
  intro u hu x r hr
  set B := ball x r with hB
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hBfin : volume B ≠ ⊤ := (measure_ball_lt_top).ne
  have hBpos : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hBrpos : 0 < volume.real B := by
    rw [Measure.real, ENNReal.toReal_pos_iff]; exact ⟨pos_iff_ne_zero.mpr hBpos, hBfin.lt_top⟩
  set g : ℂ → ℝ≥0∞ := fun y => ‖fderiv ℝ u y‖ₑ with hg
  have hgmeas : Measurable g := ((hu.continuous_fderiv (by norm_num)).eNorm).measurable
  set G := ∫⁻ y in B, g y ∂volume with hG
  have hudiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hucont : Continuous u := hudiff.continuous
  have hfdc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hconv : Convex ℝ B := convex_ball x r
  -- (1) Pointwise segment-FTC bound.
  have hpoint : ∀ z w : ℂ, (‖u z - u w‖ₑ) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, g (w + t • (z - w)) * ‖z - w‖ₑ ∂volume := by
    intro z w
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => w + s • (z - w)) (z - w) t := by
      intro t; have := ((hasDerivAt_id t).smul_const (z - w)).const_add w; simpa using this
    have hgderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (w + s • (z - w)))
        ((fderiv ℝ u (w + t • (z - w))) (z - w)) t := fun t =>
      ((hudiff (w + t • (z - w))).hasFDerivAt).comp_hasDerivAt t (hline t)
    have hlinec : Continuous (fun t : ℝ => w + t • (z - w)) := by
      have h : (fun t : ℝ => w + t • (z - w)) = fun t : ℝ => w + (t : ℂ) * (z - w) := by
        funext t; rw [Complex.real_smul]
      rw [h]; fun_prop
    have hcont : Continuous (fun t : ℝ => (fderiv ℝ u (w + t • (z - w))) (z - w)) :=
      (hfdc.comp hlinec).clm_apply continuous_const
    have hftc : u z - u w = ∫ t in (0 : ℝ)..1, (fderiv ℝ u (w + t • (z - w))) (z - w) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgderiv t)
        (hcont.intervalIntegrable _ _)]; simp
    rw [hftc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine le_trans (eNorm_integral_le_lintegral_eNorm _) (lintegral_mono (fun t => ?_))
    calc ‖(fderiv ℝ u (w + t • (z - w))) (z - w)‖ₑ
        ≤ ‖fderiv ℝ u (w + t • (z - w))‖ₑ * ‖z - w‖ₑ := by
          rw [← ofReal_norm (((fderiv ℝ u (w + t • (z - w))) (z - w))),
            ← ofReal_norm (z - w),
            show ‖fderiv ℝ u (w + t • (z - w))‖ₑ
              = ENNReal.ofReal ‖fderiv ℝ u (w + t • (z - w))‖ from
              (ofReal_norm _).symm,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((fderiv ℝ u (w + t • (z - w))).le_opNorm (z - w))
      _ = g (w + t • (z - w)) * ‖z - w‖ₑ := rfl
  -- ============================================================
  -- (3) Averaging reduction: ‖u z - u_B‖ₑ ≤ ofReal((vol.real B)⁻¹) * ∫⁻_w∈B ‖u z - u w‖ₑ.
  -- ============================================================
  have hUintB : IntegrableOn u B volume :=
    (hucont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have havg : ∀ z, u z - (⨍ w in B, u w ∂volume) = ⨍ w in B, (u z - u w) ∂volume := by
    intro z
    have hconstI : IntegrableOn (fun _ => u z) B volume := integrableOn_const hBfin
    rw [setAverage_eq, setAverage_eq, integral_sub hconstI hUintB, setIntegral_const,
      smul_sub, smul_smul, mul_comm, mul_inv_cancel₀, one_smul]
    rw [Measure.real]; simp only [ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨hBpos, hBfin⟩
  -- ============================================================
  -- (4) The double-integral bound.  Let D := ∫⁻_z∈B ∫⁻_w∈B ‖u z - u w‖ₑ.
  -- We bound  LHS ≤ ofReal((vol.real B)⁻¹) * D  and  D ≤ ofReal(8 r) * (vol B) * G,
  -- so the (vol.real B)⁻¹ cancels (vol B).
  -- ============================================================
  set D := ∫⁻ z in B, ∫⁻ w in B, ‖u z - u w‖ₑ ∂volume ∂volume with hD
  -- LHS ≤ ofReal((vol.real B)⁻¹) * D.
  have hLHS : ∫⁻ z in B, (‖u z - (⨍ w in B, u w ∂volume)‖ₑ) ∂volume ≤
      ENNReal.ofReal (volume.real B)⁻¹ * D := by
    rw [hD, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    refine Filter.Eventually.of_forall (fun z => ?_)
    rw [havg z, setAverage_eq, eNorm_smul]
    refine mul_le_mul' ?_ (eNorm_integral_le_lintegral_eNorm _)
    rw [Real.eNorm_of_nonneg (by positivity)]
  -- ============================================================
  -- (5) Triple-integral bound for D.
  -- ============================================================
  -- joint measurability used repeatedly.
  have hjm : ∀ z : ℂ, Measurable (fun p : ℂ × ℝ => g (p.1 + p.2 • (z - p.1))) := by
    intro z; apply hgmeas.comp
    have heq : (fun p : ℂ × ℝ => p.1 + p.2 • (z - p.1))
        = fun p : ℂ × ℝ => p.1 + (p.2 : ℂ) * (z - p.1) := by
      funext p; rw [Complex.real_smul]
    rw [heq]; fun_prop
  -- D ≤ ofReal(2r) * T, where T is the triple integral.
  have hzw_le : ∀ z ∈ B, ∀ w ∈ B, ‖z - w‖ₑ ≤ ENNReal.ofReal (2 * r) := by
    intro z hz w hw
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have htri : ‖z - w‖ ≤ ‖z - x‖ + ‖x - w‖ := by
      calc ‖z - w‖ = ‖(z - x) + (x - w)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - x‖ + ‖x - w‖ := norm_add_le _ _
    rw [hB, mem_ball, dist_eq_norm] at hz hw
    rw [norm_sub_rev x w] at htri
    linarith [hz, hw]
  set T := ∫⁻ z in B, ∫⁻ w in B,
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, g (w + t • (z - w)) ∂volume) ∂volume ∂volume with hT
  have hDT : D ≤ ENNReal.ofReal (2 * r) * T := by
    rw [hD, hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' hBmeas]
    refine Filter.Eventually.of_forall (fun z hz => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' hBmeas]
    refine Filter.Eventually.of_forall (fun w hw => ?_)
    refine le_trans (hpoint z w) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun s hs => ?_)
    rw [mul_comm (ENNReal.ofReal (2 * r))]
    exact mul_le_mul' (le_refl _) (hzw_le z hz w hw)
  have hT4 : T ≤ 4 * volume B * G := segment_kernel_integral_le hBmeas hconv hgmeas
  -- ============================================================
  -- (6) Assemble:  LHS ≤ ofReal((vol.real B)⁻¹) * D ≤ ofReal((vol.real B)⁻¹) * ofReal(2r) * T
  --             ≤ ofReal((vol.real B)⁻¹) * ofReal(2r) * 4 * vol B * G = ofReal(8r) * G.
  -- ============================================================
  have hvoleq : volume B = ENNReal.ofReal (volume.real B) := by
    rw [Measure.real, ENNReal.ofReal_toReal hBfin]
  calc ∫⁻ z in B, (‖u z - (⨍ w in B, u w ∂volume)‖ₑ) ∂volume
      ≤ ENNReal.ofReal (volume.real B)⁻¹ * D := hLHS
    _ ≤ ENNReal.ofReal (volume.real B)⁻¹ * (ENNReal.ofReal (2 * r) * T) :=
        mul_le_mul' (le_refl _) hDT
    _ ≤ ENNReal.ofReal (volume.real B)⁻¹ * (ENNReal.ofReal (2 * r) * (4 * volume B * G)) :=
        mul_le_mul' (le_refl _) (mul_le_mul' (le_refl _) hT4)
    _ = ENNReal.ofReal (8 * r) * G := by
        rw [hvoleq]
        rw [show ENNReal.ofReal (volume.real B)⁻¹ *
            (ENNReal.ofReal (2 * r) * (4 * ENNReal.ofReal (volume.real B) * G))
          = (ENNReal.ofReal (volume.real B)⁻¹ * ENNReal.ofReal (volume.real B))
            * (ENNReal.ofReal (2 * r) * 4 * G) from by ring]
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hBrpos),
          ENNReal.ofReal_one, one_mul]
        rw [show ENNReal.ofReal (2 * r) * 4 = ENNReal.ofReal (8 * r) from by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 from by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring]

private lemma tendsto_lintegral_enorm_of_L2 : ∀ (B : Set ℂ), MeasurableSet B → volume B ≠ ⊤ →
    ∀ (fF : ℂ → ℂ) (fnF : ℕ → ℂ → ℂ),
    (∀ n, AEStronglyMeasurable (fnF n) volume) → AEStronglyMeasurable fF volume →
    (∫⁻ z in B, ‖fF z‖ₑ ∂volume) ≠ ⊤ →
    Tendsto (fun n => eLpNorm (fun z => fnF n z - fF z) 2 (volume.restrict B)) atTop (𝓝 0) →
    Tendsto (fun n => ∫⁻ z in B, ‖fnF n z‖ₑ ∂volume) atTop
      (𝓝 (∫⁻ z in B, ‖fF z‖ₑ ∂volume)) := by
  intro B hBmeas hBfin f fn hfm hfm0 hIffin hconv
  have hdist : Tendsto (fun n => ∫⁻ z in B, ‖fn n z - f z‖ₑ ∂volume) atTop (𝓝 0) := by
    have hbound : ∀ n, (∫⁻ z in B, ‖fn n z - f z‖ₑ ∂volume)
        ≤ eLpNorm (fun z => fn n z - f z) 2 (volume.restrict B) * (volume B) ^ (1/2 : ℝ) := by
      intro n
      have h1 : (∫⁻ z in B, ‖fn n z - f z‖ₑ ∂volume)
          = eLpNorm (fun z => fn n z - f z) 1 (volume.restrict B) := by
        have hsubm : AEStronglyMeasurable (fun z => fn n z - f z) (volume.restrict B) :=
          ((hfm n).sub hfm0).restrict
        rw [eLpNorm_one_eq_lintegral_eNorm hsubm]
      rw [h1]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
        (p := 1) (q := 2) (f := fun z => fn n z - f z) (by norm_num)
        ((hfm n).sub hfm0).restrict
      rw [Measure.restrict_apply_univ,
        show (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) = (1/2 : ℝ) by norm_num] at hle
      exact hle
    have hVBfin : ((volume B) ^ (1/2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin
    have hrhs : Tendsto (fun n => eLpNorm (fun z => fn n z - f z) 2 (volume.restrict B)
        * (volume B) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hconv (Or.inr hVBfin); simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞)) tendsto_const_nhds
      hrhs (fun n => zero_le) hbound
  set If := ∫⁻ z in B, ‖f z‖ₑ ∂volume with hIf
  set dn := fun n => ∫⁻ z in B, ‖fn n z - f z‖ₑ ∂volume with hdn
  have hae : ∀ n, AEMeasurable (fun z => ‖fn n z - f z‖ₑ) (volume.restrict B) :=
    fun n => (((hfm n).sub hfm0).restrict).aemeasurable.eNorm
  have key1 : ∀ n, (∫⁻ z in B, ‖fn n z‖ₑ ∂volume) ≤ If + dn n := by
    intro n
    have : If + dn n = ∫⁻ z in B, (‖f z‖ₑ + ‖fn n z - f z‖ₑ) ∂volume := by
      rw [hIf, hdn]; simp only []; rw [lintegral_add_right' _ (hae n)]
    rw [this]
    refine lintegral_mono (fun z => ?_)
    calc ‖fn n z‖ₑ = ‖f z + (fn n z - f z)‖ₑ := by congr 1; ring
      _ ≤ ‖f z‖ₑ + ‖fn n z - f z‖ₑ := eNorm_add_le _ _
  have key2 : ∀ n, If ≤ (∫⁻ z in B, ‖fn n z‖ₑ ∂volume) + dn n := by
    intro n
    have : (∫⁻ z in B, ‖fn n z‖ₑ ∂volume) + dn n
        = ∫⁻ z in B, (‖fn n z‖ₑ + ‖fn n z - f z‖ₑ) ∂volume := by
      rw [hdn]; simp only []; rw [lintegral_add_right' _ (hae n)]
    rw [this, hIf]
    refine lintegral_mono (fun z => ?_)
    calc ‖f z‖ₑ = ‖fn n z + (f z - fn n z)‖ₑ := by congr 1; ring
      _ ≤ ‖fn n z‖ₑ + ‖f z - fn n z‖ₑ := eNorm_add_le _ _
      _ = ‖fn n z‖ₑ + ‖fn n z - f z‖ₑ := by rw [← eNorm_neg (fn n z - f z), neg_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => If - dn n) (h := fun n => If + dn n) ?_ ?_ ?_ key1
  · have : Tendsto (fun n => If - dn n) atTop (𝓝 (If - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hdist (Or.inr (by simp))
    simpa using this
  · have : Tendsto (fun n => If + dn n) atTop (𝓝 (If + 0)) :=
      Tendsto.add tendsto_const_nhds hdist
    simpa using this
  · intro n; exact tsub_le_iff_right.mpr (key2 n)

private lemma tendsto_setAverage_of_L1 : ∀ (B : Set ℂ), volume B ≠ ⊤ → volume B ≠ 0 →
    ∀ (fF : ℂ → ℂ) (fnF : ℕ → ℂ → ℂ),
    (∀ n, IntegrableOn (fnF n) B volume) → IntegrableOn fF B volume →
    Tendsto (fun n => eLpNorm (fun z => fnF n z - fF z) 1 (volume.restrict B)) atTop (𝓝 0) →
    Tendsto (fun n => ⨍ w in B, fnF n w ∂volume) atTop (𝓝 (⨍ w in B, fF w ∂volume)) := by
  intro B hBfin hBpos F Fn hFn_int hF_int hconvF
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖(⨍ w in B, Fn n w ∂volume) - (⨍ w in B, F w ∂volume)‖
      ≤ (volume.real B)⁻¹ * (eLpNorm (fun z => Fn n z - F z) 1 (volume.restrict B)).toReal := by
    intro n
    set g : ℂ → ℂ := fun z => Fn n z - F z with hgdef
    have hgint : IntegrableOn g B volume := (hFn_int n).sub hF_int
    rw [setAverage_eq, setAverage_eq, ← smul_sub,
      show (∫ x in B, Fn n x ∂volume) - ∫ x in B, F x ∂volume = ∫ x in B, g x ∂volume from
        (integral_sub (hFn_int n) hF_int).symm,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    rw [eLpNorm_one_eq_lintegral_eNorm hgint.aestronglyMeasurable]
    calc ‖∫ z in B, g z ∂volume‖
        ≤ ∫ z in B, ‖g z‖ ∂volume := norm_integral_le_integral_norm _
      _ = (∫⁻ z in B, ‖g z‖ₑ ∂volume).toReal := by
          rw [integral_norm_eq_lintegral_eNorm hgint.aestronglyMeasurable]
  have hrhs : Tendsto (fun n => (volume.real B)⁻¹ *
      (eLpNorm (fun z => Fn n z - F z) 1 (volume.restrict B)).toReal) atTop (𝓝 0) := by
    have htoreal : Tendsto
        (fun n => (eLpNorm (fun z => Fn n z - F z) 1 (volume.restrict B)).toReal)
        atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal (by norm_num)).comp hconvF
      simpa [Function.comp_def] using this
    have := htoreal.const_mul ((volume.real B)⁻¹); simpa using this
  exact squeeze_zero (fun n => norm_nonneg _) hbound hrhs

private lemma tendsto_centered_L2 : ∀ (B : Set ℂ), volume B ≠ ⊤ → volume B ≠ 0 →
    ∀ (fF : ℂ → ℂ) (fnF : ℕ → ℂ → ℂ),
    (∀ n, Continuous (fnF n)) → MemLp fF 2 volume →
    Tendsto (fun n => eLpNorm (fun z => fnF n z - fF z) 2 (volume.restrict B)) atTop (𝓝 0) →
    Tendsto (fun n => (⨍ w in B, fnF n w ∂volume) - (⨍ w in B, fF w ∂volume)) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun z => (fnF n z - (⨍ w in B, fnF n w ∂volume))
        - (fF z - (⨍ w in B, fF w ∂volume))) 2 (volume.restrict B)) atTop (𝓝 0) := by
  intro B hBfin hBpos F Fn hFn_cont hFmem hconvF hcn
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
  have hμne : (volume.restrict B) ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, Measure.restrict_apply_univ]; exact hBpos
  set cn : ℕ → ℂ := fun n => (⨍ w in B, Fn n w ∂volume) - (⨍ w in B, F w ∂volume) with hcndef
  have hbound : ∀ n, eLpNorm (fun z => (Fn n z - (⨍ w in B, Fn n w ∂volume))
        - (F z - (⨍ w in B, F w ∂volume))) 2 (volume.restrict B)
      ≤ eLpNorm (fun z => Fn n z - F z) 2 (volume.restrict B)
        + ‖cn n‖ₑ * (volume B) ^ (1 / (2 : ℝ)) := by
    intro n
    have heq : (fun z => (Fn n z - (⨍ w in B, Fn n w ∂volume))
          - (F z - (⨍ w in B, F w ∂volume)))
        = (fun z => (Fn n z - F z) + (fun _ : ℂ => -cn n) z) := by
      funext z; simp only [hcndef]; ring
    rw [heq]
    refine le_trans (eLpNorm_add_le (by norm_num)) ?_
    gcongr
    rw [eLpNorm_const (-cn n) (by norm_num) hμne, Measure.restrict_apply_univ, eNorm_neg,
      show (1 / ENNReal.toReal 2) = (1/2 : ℝ) by norm_num]
  have hrhs : Tendsto (fun n => eLpNorm (fun z => Fn n z - F z) 2 (volume.restrict B)
      + ‖cn n‖ₑ * (volume B) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => ‖cn n‖ₑ) atTop (𝓝 0) := by
      have := (continuous_eNorm.tendsto (0 : ℂ)).comp hcn
      simpa [Function.comp_def] using this
    have hVBfin : ((volume B) ^ (1/2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin
    have hc2 : Tendsto (fun n => ‖cn n‖ₑ * (volume B) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hc (Or.inr hVBfin); simpa using this
    have := hconvF.add hc2; simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
    tendsto_const_nhds hrhs (fun n => zero_le) hbound

end

open Metric in
/-- **(`poincare_one_one_ball`).** The **`(1,1)`-Poincaré inequality on a ball** for a
`W^{1,2}` primitive `F` with weak directional derivatives `Gx` (direction `1`) and `Gy`
(direction `I`). On every ball `B = ball x r` the `L¹`-mass of the oscillation of `F`
about its average is controlled by `r` times the `L¹`-mass of the **full gradient**
`‖Gx‖ + ‖Gy‖`:
`∫⁻_{B} ‖F − F_B‖ ≤ C · r · ∫⁻_{B} (‖Gx‖ + ‖Gy‖)`.

This is the lower-order companion needed in the cutoff proof of the Sobolev–Poincaré
node N1: it absorbs the cutoff-annulus commutator `(∇χ)·(F − F_B)` whose `L¹` mass is
controlled by the gradient.

**Proof (mollification route).** The witness constant is `C = 8`. We mollify `F` to a
sequence of `C¹` functions `Fₙ = ρₙ ⋆ F` (`ρₙ` a normed `ContDiffBump`), prove the
`(1,1)`-Poincaré for each smooth `Fₙ` by the all-direction segment FTC `Fₙ(z) − Fₙ(w) =
∫₀¹ ∇Fₙ(w+t(z−w))·(z−w) dt`, average over `w`, and collapse the double integral by the
affine change of variables `y = (1−t)w + tz` (Jacobian `(1−t)²` resp. `t²`) split at
`t = 1/2`, giving the scale-invariant constant `8`. We then pass `n → ∞` on the fixed ball:
the directional derivatives commute with mollification (`fderiv_conv`), `Fₙ → F` and
`ρₙ ⋆ Gᵥ → Gᵥ` in `L²(B)` (the proven `conv_tendsto`), whence both the oscillation `L¹`-mass
and the gradient `L¹`-mass converge, and the per-`n` inequality passes to the limit. -/
theorem poincare_one_one_ball :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F Gx Gy : ℂ → ℂ},
      MemLp F 2 volume → MemLp Gx 2 volume → MemLp Gy 2 volume →
      HasWeakDirDeriv 1 Gx F Set.univ → HasWeakDirDeriv Complex.I Gy F Set.univ →
        ∀ (x : ℂ) (r : ℝ), 0 < r →
          ∫⁻ z in Metric.ball x r, (‖F z - (⨍ w in Metric.ball x r, F w)‖₊ : ℝ≥0∞) ∂volume ≤
            ENNReal.ofReal (C * r) *
              ∫⁻ z in Metric.ball x r, ((‖Gx z‖₊ : ℝ≥0∞) + (‖Gy z‖₊ : ℝ≥0∞)) ∂volume := by
  refine ⟨8, by norm_num, ?_⟩
  intro F Gx Gy hF hGx hGy hGxw hGyw x r hr
  -- Mollify the weak primitives, apply the smooth estimate and pass to the limit.
  set B := ball x r with hB
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBpos : volume B ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hF_li : MeasureTheory.LocallyIntegrable F := hF.locallyIntegrable (by norm_num)
  have hGx_li : MeasureTheory.LocallyIntegrable Gx := hGx.locallyIntegrable (by norm_num)
  have hGy_li : MeasureTheory.LocallyIntegrable Gy := hGy.locallyIntegrable (by norm_num)
  set φ₀ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / (n + 2), 2 / (n + 2), by positivity, by
      rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num⟩ with hφ₀
  have hφ₀rout : Tendsto (fun n => (φ₀ n).rOut) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => (φ₀ n).rOut) = fun n : ℕ => (2 : ℝ) / (n + 2) := rfl
    rw [heq]
    exact Filter.Tendsto.div_atTop tendsto_const_nhds
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set ρ : ℕ → ℂ → ℝ := fun n => (φ₀ n).normed volume with hρ
  have hρ_smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ n) := fun n => (φ₀ n).contDiff_normed
  have hρ_cs : ∀ n, HasCompactSupport (ρ n) := fun n => (φ₀ n).hasCompactSupport_normed
  have hρ_cont : ∀ n, Continuous (ρ n) := fun n => (hρ_smooth n).continuous
  set Fn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρ n) F (ContinuousLinearMap.lsmul ℝ ℝ) volume with hFn
  set Gxn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρ n) Gx (ContinuousLinearMap.lsmul ℝ ℝ) volume with hGxn
  set Gyn : ℕ → ℂ → ℂ := fun n =>
    MeasureTheory.convolution (ρ n) Gy (ContinuousLinearMap.lsmul ℝ ℝ) volume with hGyn
  have hFn_cd : ∀ n, ContDiff ℝ 1 (Fn n) := fun n =>
    HasCompactSupport.contDiff_convolution_left _ (hρ_cs n)
      ((hρ_smooth n).of_le (by exact_mod_cast le_top)) hF_li
  have hdx : ∀ n z, (fderiv ℝ (Fn n) z) 1 = Gxn n z := fun n z =>
    fderiv_convolution_eq_of_weakDirDeriv hGxw hF_li hGx_li (hρ_smooth n) (hρ_cs n) z
  have hdy : ∀ n z, (fderiv ℝ (Fn n) z) Complex.I = Gyn n z := fun n z =>
    fderiv_convolution_eq_of_weakDirDeriv hGyw hF_li hGy_li (hρ_smooth n) (hρ_cs n) z
  have hGxn_cont : ∀ n, Continuous (Gxn n) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρ_cs n) (hρ_cont n) hGx_li
  have hGyn_cont : ∀ n, Continuous (Gyn n) := fun n =>
    HasCompactSupport.continuous_convolution_left _ (hρ_cs n) (hρ_cont n) hGy_li
  have hBfinm : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBfin.lt_top⟩
  -- L²(B) and L¹(B) convergence of Fn, Gxn, Gyn.
  have hconvF2 : Tendsto (fun n => eLpNorm (fun z => Fn n z - F z) 2 (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
      tendsto_const_nhds (convolution_tends_to_L2 hF φ₀ hφ₀rout) (fun n => zero_le)
      (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hconvGx : Tendsto (fun n => eLpNorm (fun z => Gxn n z - Gx z) 2 (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
      tendsto_const_nhds (convolution_tends_to_L2 hGx φ₀ hφ₀rout) (fun n => zero_le)
      (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hconvGy : Tendsto (fun n => eLpNorm (fun z => Gyn n z - Gy z) 2 (volume.restrict B))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
      tendsto_const_nhds (convolution_tends_to_L2 hGy φ₀ hφ₀rout) (fun n => zero_le)
      (fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hconvF1 : Tendsto (fun n => eLpNorm (fun z => Fn n z - F z) 1 (volume.restrict B))
      atTop (𝓝 0) := by
    have hb : ∀ n, eLpNorm (fun z => Fn n z - F z) 1 (volume.restrict B)
        ≤ eLpNorm (fun z => Fn n z - F z) 2 (volume.restrict B) * (volume B) ^ (1/2 : ℝ) := by
      intro n
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
        (p := 1) (q := 2) (f := fun z => Fn n z - F z) (by norm_num)
        (((hFn_cd n).continuous.aestronglyMeasurable.sub hF.aestronglyMeasurable).restrict)
      rwa [Measure.restrict_apply_univ,
        show (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2) = (1/2 : ℝ) by norm_num] at hle
    have hVBfin : ((volume B) ^ (1/2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
      tendsto_const_nhds ?_ (fun n => zero_le) hb
    have := ENNReal.Tendsto.mul_const hconvF2 (Or.inr hVBfin); simpa using this
  have hFn_intB : ∀ n, IntegrableOn (Fn n) B volume := fun n =>
    ((hFn_cd n).continuous.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hF_intB : IntegrableOn F B volume :=
    (hF_li.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have havgconv : Tendsto (fun n => (⨍ w in B, Fn n w ∂volume) - (⨍ w in B, F w ∂volume))
      atTop (𝓝 0) := by
    have h0 := tendsto_setAverage_of_L1 B hBfin hBpos F Fn hFn_intB hF_intB hconvF1
    have := h0.sub (tendsto_const_nhds (x := ⨍ w in B, F w ∂volume)); simpa using this
  have hLHSconv : Tendsto (fun n => eLpNorm (fun z => (Fn n z - (⨍ w in B, Fn n w ∂volume))
        - (F z - (⨍ w in B, F w ∂volume))) 2 (volume.restrict B)) atTop (𝓝 0) :=
    tendsto_centered_L2 B hBfin hBpos F Fn (fun n => (hFn_cd n).continuous) hF hconvF2 havgconv
  -- finiteness of the L¹(B) norms of F-F_B, Gx, Gy.
  have hGxfin : (∫⁻ z in B, ‖Gx z‖ₑ ∂volume) ≠ ⊤ := by
    have h1 : MemLp Gx 1 (volume.restrict B) := (hGx.restrict B).mono_exponent (by norm_num)
    have := h1.eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable] at this
    exact this.ne
  have hGyfin : (∫⁻ z in B, ‖Gy z‖ₑ ∂volume) ≠ ⊤ := by
    have h1 : MemLp Gy 1 (volume.restrict B) := (hGy.restrict B).mono_exponent (by norm_num)
    have := h1.eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable] at this
    exact this.ne
  have hOscfin : (∫⁻ z in B, ‖F z - (⨍ w in B, F w ∂volume)‖ₑ ∂volume) ≠ ⊤ := by
    have hmem : MemLp (fun z => F z - (⨍ w in B, F w ∂volume)) 1 (volume.restrict B) := by
      refine MemLp.sub ((hF.restrict B).mono_exponent (by norm_num)) ?_
      exact memLp_const _
    have := hmem.eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable] at this; exact this.ne
  -- Integral-convergence of LHS and RHS.
  have hRGx : Tendsto (fun n => ∫⁻ z in B, ‖Gxn n z‖ₑ ∂volume) atTop
      (𝓝 (∫⁻ z in B, ‖Gx z‖ₑ ∂volume)) :=
    tendsto_lintegral_enorm_of_L2 B hBmeas hBfin Gx Gxn
      (fun n => (hGxn_cont n).aestronglyMeasurable) hGx.aestronglyMeasurable hGxfin hconvGx
  have hRGy : Tendsto (fun n => ∫⁻ z in B, ‖Gyn n z‖ₑ ∂volume) atTop
      (𝓝 (∫⁻ z in B, ‖Gy z‖ₑ ∂volume)) :=
    tendsto_lintegral_enorm_of_L2 B hBmeas hBfin Gy Gyn
      (fun n => (hGyn_cont n).aestronglyMeasurable) hGy.aestronglyMeasurable hGyfin hconvGy
  have hLHSlim : Tendsto (fun n => ∫⁻ z in B, ‖(Fn n z - (⨍ w in B, Fn n w ∂volume))
        - (F z - (⨍ w in B, F w ∂volume)) + (F z - (⨍ w in B, F w ∂volume))‖ₑ ∂volume) atTop
      (𝓝 (∫⁻ z in B, ‖F z - (⨍ w in B, F w ∂volume)‖ₑ ∂volume)) := by
    refine tendsto_lintegral_enorm_of_L2 B hBmeas hBfin (fun z => F z - (⨍ w in B, F w ∂volume))
      (fun n z => (Fn n z - (⨍ w in B, Fn n w ∂volume)) - (F z - (⨍ w in B, F w ∂volume))
        + (F z - (⨍ w in B, F w ∂volume))) ?_ ?_ hOscfin ?_
    · intro n
      have hFnCenter : AEStronglyMeasurable (fun z => Fn n z - (⨍ w in B, Fn n w ∂volume))
          volume := (hFn_cd n).continuous.aestronglyMeasurable.sub aestronglyMeasurable_const
      have hFCenter : AEStronglyMeasurable (fun z => F z - (⨍ w in B, F w ∂volume))
          volume := hF.aestronglyMeasurable.sub aestronglyMeasurable_const
      exact (hFnCenter.sub hFCenter).add hFCenter
    · exact hF.aestronglyMeasurable.sub aestronglyMeasurable_const
    · simpa using hLHSconv
  -- The per-n smooth Poincaré inequality.
  have hper : ∀ n, ∫⁻ z in B, ‖Fn n z - (⨍ w in B, Fn n w ∂volume)‖ₑ ∂volume
      ≤ ENNReal.ofReal (8 * r) *
        ((∫⁻ z in B, ‖Gxn n z‖ₑ ∂volume) + ∫⁻ z in B, ‖Gyn n z‖ₑ ∂volume) := by
    intro n
    refine le_trans (poincare_smooth_ball (Fn n) (hFn_cd n) x r hr) ?_
    refine mul_le_mul' (le_refl _) ?_
    -- ∫⁻_B ‖∇Fn‖ₑ ≤ ∫⁻_B (‖Gxn‖ₑ + ‖Gyn‖ₑ).
    rw [← lintegral_add_left' ((hGxn_cont n).aestronglyMeasurable.aemeasurable.eNorm.restrict)]
    refine lintegral_mono (fun z => ?_)
    -- pointwise ‖fderiv (Fn n) z‖ₑ ≤ ‖(fderiv (Fn n) z) 1‖ₑ + ‖(fderiv (Fn n) z) I‖ₑ
    have hptw : ‖fderiv ℝ (Fn n) z‖ ≤
        ‖(fderiv ℝ (Fn n) z) 1‖ + ‖(fderiv ℝ (Fn n) z) Complex.I‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro w
      have hdecomp : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      have hmap : (fderiv ℝ (Fn n) z) w
          = w.re • (fderiv ℝ (Fn n) z) 1 + w.im • (fderiv ℝ (Fn n) z) Complex.I := by
        conv_lhs => rw [hdecomp]; rw [map_add, map_smul, map_smul]
      rw [hmap]
      calc ‖w.re • (fderiv ℝ (Fn n) z) 1 + w.im • (fderiv ℝ (Fn n) z) Complex.I‖
          ≤ ‖w.re • (fderiv ℝ (Fn n) z) 1‖ + ‖w.im • (fderiv ℝ (Fn n) z) Complex.I‖ :=
            norm_add_le _ _
        _ = |w.re| * ‖(fderiv ℝ (Fn n) z) 1‖ + |w.im| * ‖(fderiv ℝ (Fn n) z) Complex.I‖ := by
            rw [Complex.real_smul, Complex.real_smul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖w‖ * ‖(fderiv ℝ (Fn n) z) 1‖ + ‖w‖ * ‖(fderiv ℝ (Fn n) z) Complex.I‖ := by
            gcongr
            · exact abs_re_le_norm w
            · exact abs_im_le_norm w
        _ = (‖(fderiv ℝ (Fn n) z) 1‖ + ‖(fderiv ℝ (Fn n) z) Complex.I‖) * ‖w‖ := by ring
    calc ‖fderiv ℝ (Fn n) z‖ₑ
        ≤ ‖(fderiv ℝ (Fn n) z) 1‖ₑ + ‖(fderiv ℝ (Fn n) z) Complex.I‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hptw
      _ = ‖Gxn n z‖ₑ + ‖Gyn n z‖ₑ := by rw [hdx n z, hdy n z]
  -- Pass to the limit.
  have hLHSeq : (fun n => ∫⁻ z in B, ‖(Fn n z - (⨍ w in B, Fn n w ∂volume))
        - (F z - (⨍ w in B, F w ∂volume)) + (F z - (⨍ w in B, F w ∂volume))‖ₑ ∂volume)
      = fun n => ∫⁻ z in B, ‖Fn n z - (⨍ w in B, Fn n w ∂volume)‖ₑ ∂volume := by
    funext n
    refine lintegral_congr (fun z => ?_)
    congr 1; ring
  rw [hLHSeq] at hLHSlim
  -- RHS limit.
  have hRHSlim : Tendsto (fun n => ENNReal.ofReal (8 * r) *
      ((∫⁻ z in B, ‖Gxn n z‖ₑ ∂volume) + ∫⁻ z in B, ‖Gyn n z‖ₑ ∂volume)) atTop
      (𝓝 (ENNReal.ofReal (8 * r) *
        ((∫⁻ z in B, ‖Gx z‖ₑ ∂volume) + ∫⁻ z in B, ‖Gy z‖ₑ ∂volume))) :=
    ENNReal.Tendsto.const_mul (hRGx.add hRGy)
      (Or.inr ENNReal.ofReal_ne_top)
  have hfinal : ∫⁻ z in B, ‖F z - (⨍ w in B, F w ∂volume)‖ₑ ∂volume
      ≤ ENNReal.ofReal (8 * r) *
        ((∫⁻ z in B, ‖Gx z‖ₑ ∂volume) + ∫⁻ z in B, ‖Gy z‖ₑ ∂volume) :=
    le_of_tendsto_of_tendsto' hLHSlim hRHSlim hper
  -- Reconcile ‖·‖₊-coercions and the averaging notation with the goal.
  have hcoeL : (fun z => (‖F z - (⨍ w in B, F w)‖₊ : ℝ≥0∞))
      = fun z => ‖F z - (⨍ w in B, F w ∂volume)‖ₑ := by funext z; rw [← eNorm_eq_nnNorm]
  have hcoeR : (fun z => (‖Gx z‖₊ : ℝ≥0∞) + (‖Gy z‖₊ : ℝ≥0∞))
      = fun z => ‖Gx z‖ₑ + ‖Gy z‖ₑ := by funext z; rw [← eNorm_eq_nnNorm, ← eNorm_eq_nnNorm]
  rw [show (⨍ w in B, F w) = (⨍ w in B, F w ∂volume) from rfl]
  rw [hcoeL]
  rw [show (∫⁻ z in B, ((‖Gx z‖₊ : ℝ≥0∞) + (‖Gy z‖₊ : ℝ≥0∞)) ∂volume)
      = ∫⁻ z in B, (‖Gx z‖ₑ + ‖Gy z‖ₑ) ∂volume from by rw [hcoeR]]
  rw [lintegral_add_left' (hGx.aestronglyMeasurable.aemeasurable.eNorm.restrict)]
  exact hfinal


end NoWanderingDomains
