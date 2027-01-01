/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import LeanPool.MandelbrotLocalConnectivity.Quotient
public import LeanPool.MandelbrotLocalConnectivity.Cylinder

/-! # Koebe's theorems, proved

Area theorem (sharp first coefficient), `|a₂| ≤ 2`, distortion and growth for univalent functions
on the unit
disk. These are textbook results that Mathlib does not contain. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Koebe

/-- The annulus `ε < |z| < r`. -/
def ann (ε r : ℝ) : Set ℂ := {z | ε < ‖z‖ ∧ ‖z‖ < r}

lemma isOpen_ann (ε r : ℝ) : IsOpen (ann ε r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- An integral over an annulus is bounded below by lower bounds of the circle integrals. -/
lemma polar_lower {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) {g : ℂ → ℝ} {m : ℝ → ℝ}
    (hg : ContinuousOn g (ann ε r)) (hg0 : ∀ z, 0 ≤ g z) (hm : ContinuousOn m (Icc ε r))
    (hm0 : ∀ ρ ∈ Ioo ε r, 0 ≤ m ρ)
    (h : ∀ ρ ∈ Ioo ε r, m ρ ≤ ∫ θ in (-π)..π, g (circleMap 0 ρ θ)) :
    ENNReal.ofReal (∫ ρ in ε..r, ρ * m ρ) ≤ ∫⁻ z in ann ε r, ENNReal.ofReal (g z) := by
  have hmem : ∀ ρ ∈ Ioo ε r, ∀ θ : ℝ, circleMap 0 ρ θ ∈ ann ε r := fun ρ hρ θ => by
    have : ‖circleMap 0 ρ θ‖ = ρ := by simp [circleMap, abs_of_pos (hε.trans hρ.1)]
    exact ⟨by rw [this]; exact hρ.1, by rw [this]; exact hρ.2⟩
  have hpol := Complex.lintegral_comp_polarCoord_symm
    ((ann ε r).indicator fun z => ENNReal.ofReal (g z))
  rw [lintegral_indicator (isOpen_ann ε r).measurableSet] at hpol
  rw [← hpol]
  have hsub : Ioo ε r ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono (fun x hx => hε.trans hx.1) subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hpt : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply]; simp [circleMap, Complex.exp_mul_I]
  have hval : ∀ p ∈ Ioo ε r ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 •
      (ann ε r).indicator (fun z => ENNReal.ofReal (g z)) (Complex.polarCoord.symm p)
      = ENNReal.ofReal (p.1 * g (circleMap 0 p.1 p.2)) := fun p hp => by
    rw [hpt, indicator_of_mem (hmem _ hp.1 _), smul_eq_mul, ENNReal.ofReal_mul (hε.trans hp.1.1).le]
  have hS : MeasurableSet (Ioo ε r ×ˢ Ioo (-π) π) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hS hval]
  have hcirc : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by unfold circleMap; fun_prop
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * g (circleMap 0 p.1 p.2)))
      ((volume.restrict (Ioo ε r)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_fst.mul
      (hg.comp hcirc.continuousOn fun p (hp : p ∈ Ioo ε r ×ˢ Ioo (-π) π) =>
        hmem _ hp.1 _))).aemeasurable hS
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas]
  have hint : IntegrableOn (fun ρ => ρ * m ρ) (Ioo ε r) :=
    ((continuousOn_id.mul hm).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hεr.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint]
  · refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
    have hc : Continuous fun θ : ℝ => ρ * g (circleMap 0 ρ θ) :=
      continuous_const.mul (hg.comp_continuous (continuous_circleMap 0 ρ) (hmem ρ hρ))
    have h1 : ρ * m ρ ≤ ∫ θ in Ioo (-π) π, ρ * g (circleMap 0 ρ θ) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h ρ hρ) (hε.trans hρ.1).le
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact Eventually.of_forall fun θ => mul_nonneg (hε.trans hρ.1).le (hg0 _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    exact mul_nonneg (hε.trans hρ.1).le (hm0 ρ hρ)

/-- Mean value property over `[-π, π]`, for the real part. -/
lemma integral_re_circle {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hH : DifferentiableOn ℂ H (ball 0 1))
    (hρ1 : ρ < 1) (h0 : H 0 = 0) : ∫ θ in (-π)..π, (H (circleMap 0 ρ θ)).re = 0 := by
  have hsub : closedBall (0 : ℂ) |ρ| ⊆ ball 0 1 := by
    rw [abs_of_pos hρ]; exact closedBall_subset_ball hρ1
  have hav := ((hH.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl :
    DiffContOnCl ℂ H (ball 0 |ρ|)).circleAverage
  have hcont : Continuous fun θ : ℝ => H (circleMap 0 ρ θ) :=
    hH.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ =>
      hsub (by simp [circleMap, abs_of_pos hρ])
  have hper : Function.Periodic (fun θ : ℝ => H (circleMap 0 ρ θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 ρ θ]
  have e : ∫ θ in (-π)..π, H (circleMap 0 ρ θ) = ∫ θ in (0 : ℝ)..2 * π, H (circleMap 0 ρ θ) := by
    have := hper.intervalIntegral_add_eq (-π) 0
    rw [zero_add] at this
    rw [← this]; congr 1; ring
  have h2 : ∫ θ in (-π)..π, H (circleMap 0 ρ θ) = 0 := by
    rw [Real.circleAverage_def, h0, smul_eq_zero] at hav
    rw [e]; exact hav.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have h3 := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hcont.intervalIntegrable (-π) π)
  simp only [Complex.reCLM_apply] at h3
  rw [h3, h2]; simp

/-- Lower bound for the area of the image of an annulus under `1/z + φ`. -/
lemma area_ann {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (fun z => z⁻¹ + φ z) (ball 0 1 \ {0})) {ε r : ℝ}
    (hε : 0 < ε) (hεr : ε < r) (hr : r < 1) :
    ENNReal.ofReal (π * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + (r ^ 2 - ε ^ 2) * ‖deriv φ 0‖ ^ 2))
      ≤ volume ((fun z => z⁻¹ + φ z) '' ann ε r) := by
  set b := deriv φ 0 with hb
  have hA : ann ε r ⊆ ball 0 1 \ {0} := fun z hz =>
    ⟨mem_ball_zero_iff.2 (hz.2.trans hr), norm_pos_iff.1 (hε.trans hz.1)⟩
  have hd : ∀ z ∈ ann ε r, HasDerivAt (fun z => z⁻¹ + φ z) (-(z ^ 2)⁻¹ + deriv φ z) z := fun z hz =>
    (hasDerivAt_inv (hA hz).2).add
      (hφ.differentiableAt (isOpen_ball.mem_nhds (hA hz).1)).hasDerivAt
  rw [Cyl.volume_image (isOpen_ann ε r) (fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt)
    (hinj.mono hA), setLIntegral_congr_fun (isOpen_ann ε r).measurableSet
    (g := fun z => ENNReal.ofReal (‖-(z ^ 2)⁻¹ + deriv φ z‖ ^ 2)) fun z hz => by
      rw [(hd z hz).deriv]]
  have hφ' := hφ.deriv isOpen_ball
  refine le_trans (le_of_eq ?_) (polar_lower (m := fun ρ => 2 * π * ((ρ ^ 4)⁻¹ + ‖b‖ ^ 2)) hε hεr ?_
    (fun z => sq_nonneg _) ?_ (fun ρ hρ => by positivity) ?_)
  · congr 1
    have h1 : ∀ x ∈ uIcc ε r, HasDerivAt (fun ρ : ℝ => π * (‖b‖ ^ 2 * ρ ^ 2 - (ρ ^ 2)⁻¹))
        (x * (2 * π * ((x ^ 4)⁻¹ + ‖b‖ ^ 2))) x := fun x hx => by
      rw [uIcc_of_le hεr.le] at hx
      have hx0 : x ≠ 0 := (hε.trans_le hx.1).ne'
      have := (((hasDerivAt_pow 2 x).const_mul (‖b‖ ^ 2)).sub
        ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0))).const_mul π
      convert this using 1
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
    · rw [inv_pow, inv_pow]; ring
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [uIcc_of_le hεr.le] at hx
      have hx0 : x ^ 4 ≠ 0 := pow_ne_zero 4 (hε.trans_le hx.1).ne'
      exact (continuousAt_id.mul (continuousAt_const.mul
        (((continuousAt_id.pow 4).inv₀ hx0).add continuousAt_const))).continuousWithinAt
  · refine ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.add (ContinuousOn.neg
      (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hA hz).2))
      (hφ'.continuousOn.mono fun z hz => (hA hz).1))) 2
  · intro x hx
    have hx0 : x ^ 4 ≠ 0 := pow_ne_zero 4 (hε.trans_le hx.1).ne'
    exact (continuousAt_const.mul (((continuousAt_id.pow 4).inv₀ hx0).add
      continuousAt_const)).continuousWithinAt
  · intro ρ hρ
    have hρ0 : 0 < ρ := hε.trans hρ.1
    have hρ1 : ρ < 1 := hρ.2.trans hr
    -- the holomorphic comparison term
    let H : ℂ → ℂ := fun z => 2 * ((deriv φ z - b) * (conj b - z ^ 2 / (ρ : ℂ) ^ 4)) -
      2 * (b * z ^ 2) / (ρ : ℂ) ^ 4
    have hH : DifferentiableOn ℂ H (ball 0 1) := by
      refine DifferentiableOn.sub ((DifferentiableOn.mul (hφ'.sub_const _) ?_).const_mul _) ?_
      · fun_prop
      · fun_prop
    have hH0 : H 0 = 0 := by simp [H, hb]
    have hpoint : ∀ z : ℂ, ‖z‖ = ρ →
        (ρ ^ 4)⁻¹ + ‖b‖ ^ 2 + (H z).re ≤ ‖-(z ^ 2)⁻¹ + deriv φ z‖ ^ 2 := by
      intro z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact hρ0)
      have hinv : (z ^ 2)⁻¹ = conj (z ^ 2) / (ρ : ℂ) ^ 4 := by
        have : z ^ 2 * conj (z ^ 2) = (ρ : ℂ) ^ 4 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]; push_cast; ring
        rw [← this]; field_simp [hz0, (map_ne_zero (starRingEnd ℂ)).2 (pow_ne_zero 2 hz0)]
      have hP : ‖-(z ^ 2)⁻¹ + b‖ ^ 2 =
          (ρ ^ 4)⁻¹ + ‖b‖ ^ 2 - (2 * (b * z ^ 2) / (ρ : ℂ) ^ 4).re := by
        have e1 : (2 * (b * z ^ 2) / (ρ : ℂ) ^ 4) = ((2 / ρ ^ 4 : ℝ) : ℂ) * (b * z ^ 2) := by
          push_cast; ring
        have e2 : -(z ^ 2)⁻¹ = -(((1 / ρ ^ 4 : ℝ) : ℂ) * conj (z ^ 2)) := by
          rw [hinv]; push_cast; ring
        have e3 : Complex.normSq (z ^ 2) = ρ ^ 4 := by
          rw [Complex.normSq_eq_norm_sq, norm_pow, hz]; ring
        rw [e1, e2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
        generalize z ^ 2 = u at e3 ⊢
        have hρ4 : ρ ^ 4 ≠ 0 := by positivity
        rw [Complex.normSq_apply] at e3
        have : (ρ ^ 4)⁻¹ = (1 / ρ ^ 4) ^ 2 * (u.re * u.re + u.im * u.im) := by
          rw [e3]; field_simp
        rw [this]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
          Complex.neg_im, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.mul_re]
        ring
      have hcross : conj (-(z ^ 2)⁻¹ + b) = conj b - z ^ 2 / (ρ : ℂ) ^ 4 := by
        rw [hinv]
        simp only [map_add, map_neg, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal]
        ring
      have := Quot.sq_expand (-(z ^ 2)⁻¹ + deriv φ z) (-(z ^ 2)⁻¹ + b)
      rw [this, hP, hcross]
      have e4 : (H z).re = 2 * ((conj b - z ^ 2 / (ρ : ℂ) ^ 4) *
          (-(z ^ 2)⁻¹ + deriv φ z - (-(z ^ 2)⁻¹ + b))).re - (2 * (b * z ^ 2) / (ρ : ℂ) ^ 4).re := by
        have : H z = ((2 : ℝ) : ℂ) * ((conj b - z ^ 2 / (ρ : ℂ) ^ 4) *
          (-(z ^ 2)⁻¹ + deriv φ z - (-(z ^ 2)⁻¹ + b))) - 2 * (b * z ^ 2) / (ρ : ℂ) ^ 4 := by
          simp only [H]; push_cast; ring
        rw [this, Complex.sub_re, Complex.re_ofReal_mul]
      rw [e4]
      nlinarith [sq_nonneg ‖-(z ^ 2)⁻¹ + deriv φ z - (-(z ^ 2)⁻¹ + b)‖]
    have hnorm : ∀ θ : ℝ, ‖circleMap 0 ρ θ‖ = ρ := fun θ => by simp [circleMap, abs_of_pos hρ0]
    have hmem : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ => by
      rw [mem_ball_zero_iff, hnorm]; exact hρ1
    have hc1 : Continuous fun θ : ℝ => (H (circleMap 0 ρ θ)).re :=
      Complex.continuous_re.comp (hH.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmem)
    have hc2 : Continuous fun θ : ℝ =>
        ‖-(circleMap 0 ρ θ ^ 2)⁻¹ + deriv φ (circleMap 0 ρ θ)‖ ^ 2 := by
      refine (Continuous.norm (Continuous.add (Continuous.neg (Continuous.inv₀
        ((continuous_circleMap 0 ρ).pow 2) fun θ => pow_ne_zero 2 ?_)) ?_)).pow 2
      · exact norm_pos_iff.1 (by rw [hnorm]; exact hρ0)
      · exact hφ'.continuousOn.comp_continuous (continuous_circleMap 0 ρ) hmem
    calc 2 * π * ((ρ ^ 4)⁻¹ + ‖b‖ ^ 2)
        = ∫ θ in (-π)..π, ((ρ ^ 4)⁻¹ + ‖b‖ ^ 2 + (H (circleMap 0 ρ θ)).re) := by
          rw [intervalIntegral.integral_add (by simp) (hc1.intervalIntegrable _ _),
            integral_re_circle hρ0 hH hρ1 hH0, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((continuous_const.add hc1).intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
          fun θ _ => hpoint _ (hnorm θ)

/-- The real-linear map `w ↦ w - a conj w`. -/
noncomputable def shear (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ - ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)

lemma shear_apply (a w : ℂ) : shear a w = w - conj w * a := by simp [shear]

lemma det_shear (a : ℂ) : LinearMap.det (shear a : ℂ →ₗ[ℝ] ℂ) = 1 - ‖a‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, shear_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **Area theorem**, first coefficient: if `1/z + φ(z)` is injective on the punctured disk,
`|φ'(0)| ≤ 1`. -/
theorem norm_deriv_le_one {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (fun z => z⁻¹ + φ z) (ball 0 1 \ {0})) : ‖deriv φ 0‖ ≤ 1 := by
  set b := deriv φ 0 with hb
  set B := ‖b‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  -- second-order remainder
  let φ₂ := dslope (dslope φ 0) 0
  have h01 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hφ₂ : DifferentiableOn ℂ φ₂ (ball 0 1) :=
    (differentiableOn_dslope h01).2 ((differentiableOn_dslope h01).2 hφ)
  have hexp : ∀ z, φ z = φ 0 + b * z + z ^ 2 * φ₂ z := by
    intro z
    have h1 := sub_smul_dslope φ 0 z
    have h2 := sub_smul_dslope (dslope φ 0) 0 z
    rw [dslope_same] at h2
    simp only [sub_zero, smul_eq_mul] at h1 h2
    have : φ z = φ 0 + z * dslope φ 0 z := by rw [h1]; ring
    rw [this, show dslope φ 0 z = b + z * φ₂ z by rw [h2]; ring]; ring
  -- the bound for each radius `r < 1`
  have main : ∀ r ∈ Ioo (0 : ℝ) 1, r ^ 2 * B ^ 2 ≤ r⁻¹ ^ 2 := by
    intro r hr
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (hφ₂.continuousOn.mono (closedBall_subset_ball hr.2))
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self hr.1.le))
    set K' := K + B * (B + K) with hK'
    have hK'0 : 0 ≤ K' := by positivity
    have step : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - (B * ε ^ 2) ^ 2) *
        (1 - ε ^ 2 * r⁻¹ ^ 2 + ε ^ 2 * ((r ^ 2 - ε ^ 2) * B ^ 2)) ≤ (1 + K' * ε ^ 3) ^ 2 := by
      have hs1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := nhdsWithin_le_nhds (gt_mem_nhds hr.1)
      have hs2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (2 * (B + K) + 1)⁻¹ :=
        nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
      filter_upwards [hs1, hs2, self_mem_nhdsWithin] with ε hεr hεK hε
      rw [mem_Ioi] at hε
      have hε1 : ε < 1 := hεr.trans hr.2
      have hεK' : ε * (2 * (B + K) + 1) < 1 := by
        have := mul_lt_mul_of_pos_right hεK (show 0 < 2 * (B + K) + 1 by positivity)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have harea := area_ann hφ hinj hε hεr hr.2
      set G : ℂ → ℂ := fun z => z⁻¹ + φ z
      set L := shear (b * (ε : ℂ) ^ 2)
      -- the image lies in a disk after the shear
      have hsub : L '' (G '' ann ε r) ⊆ closedBall (L (φ 0)) (ε⁻¹ + K' * ε ^ 2) := by
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [mem_closedBall_iff_norm, ← map_sub, shear_apply]
        set t := ‖z‖ with ht
        have ht0 : 0 < t := hε.trans hz.1
        have ht1 : t < 1 := hz.2.trans hr.2
        have hz0 : z ≠ 0 := norm_pos_iff.1 ht0
        have hcz : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hz0
        have hφ₂z : ‖φ₂ z‖ ≤ K := hK z (mem_closedBall_zero_iff.2 hz.2.le)
        have hbe : ‖b * (ε : ℂ) ^ 2‖ = B * ε ^ 2 := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
        have e1 : G z - φ 0 - conj (G z - φ 0) * (b * (ε : ℂ) ^ 2)
            = z⁻¹ + b * (z - (ε : ℂ) ^ 2 * (conj z)⁻¹) + z ^ 2 * φ₂ z
              - conj (b * z + z ^ 2 * φ₂ z) * (b * (ε : ℂ) ^ 2) := by
          simp only [G]; rw [hexp z]
          simp only [map_add, map_sub, map_mul, map_inv₀, map_pow]; ring
        have e2 : ‖z - (ε : ℂ) ^ 2 * (conj z)⁻¹‖ = (t ^ 2 - ε ^ 2) / t := by
          have : z - (ε : ℂ) ^ 2 * (conj z)⁻¹ = ((t ^ 2 - ε ^ 2 : ℝ) : ℂ) * (conj z)⁻¹ := by
            have h := Complex.mul_conj z
            rw [Complex.normSq_eq_norm_sq, ← ht] at h
            rw [eq_mul_inv_iff_mul_eq₀ hcz, sub_mul, mul_assoc, inv_mul_cancel₀ hcz, h]
            push_cast; ring
          rw [this, norm_mul, norm_inv, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg]
          · rfl
          · have := hz.1; nlinarith
        have e3 : ‖b * z + z ^ 2 * φ₂ z‖ ≤ B + K := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
          have : t ^ 2 ≤ 1 := by nlinarith
          have h1 : B * t ≤ B := by nlinarith
          have h2 : t ^ 2 * ‖φ₂ z‖ ≤ K := by nlinarith [norm_nonneg (φ₂ z)]
          exact add_le_add h1 h2
        rw [e1]
        have hb1 : ‖z⁻¹ + b * (z - (ε : ℂ) ^ 2 * (conj z)⁻¹) + z ^ 2 * φ₂ z
              - conj (b * z + z ^ 2 * φ₂ z) * (b * (ε : ℂ) ^ 2)‖
            ≤ t⁻¹ + B * ((t ^ 2 - ε ^ 2) / t) + t ^ 2 * K + (B + K) * (B * ε ^ 2) := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_inv z).le ?_)) ?_)) ?_)
          · rw [norm_mul, e2]
          · rw [norm_mul, norm_pow]; gcongr
          · rw [norm_mul, RCLike.norm_conj, hbe]; gcongr
        refine hb1.trans ?_
        have hzε := hz.1
        -- `1/ε - 1/t` dominates
        have key : B * ((t ^ 2 - ε ^ 2) / t) + (t ^ 2 - ε ^ 2) * K ≤ ε⁻¹ - t⁻¹ := by
          have e4 : ε⁻¹ - t⁻¹ - (B * ((t ^ 2 - ε ^ 2) / t) + (t ^ 2 - ε ^ 2) * K)
              = (t - ε) * (1 - ε * (t + ε) * (B + K * t)) / (ε * t) := by
            field_simp; ring
          have h5 : ε * (t + ε) * (B + K * t) ≤ 1 := by
            have h6 : (t + ε) * (B + K * t) ≤ 2 * (B + K) := by
              have : B + K * t ≤ B + K := by nlinarith
              nlinarith [mul_nonneg hK0 ht0.le]
            nlinarith
          have : 0 ≤ (t - ε) * (1 - ε * (t + ε) * (B + K * t)) / (ε * t) :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
          linarith
        rw [hK']; nlinarith
      have hvol := measure_mono (μ := volume) hsub
      rw [Measure.addHaar_image_continuousLinearMap, det_shear, Complex.volume_closedBall] at hvol
      have hbe : ‖b * (ε : ℂ) ^ 2‖ = B * ε ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have hdet : 0 ≤ 1 - (B * ε ^ 2) ^ 2 := by
        have : B * ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hB0 hε.le, mul_nonneg hK0 hε.le]
        have : 0 ≤ B * ε ^ 2 := by positivity
        nlinarith
      rw [hbe, abs_of_nonneg hdet] at hvol
      have h7 := (mul_le_mul_right harea (ENNReal.ofReal (1 - (B * ε ^ 2) ^ 2))).trans hvol
      rw [← ENNReal.ofReal_mul hdet, ← ENNReal.ofReal_pow (by positivity),
        show ((NNReal.pi : NNReal) : ℝ≥0∞) = ENNReal.ofReal π by
          rw [ENNReal.ofReal, ← NNReal.coe_real_pi, Real.toNNReal_coe],
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
      have h8 : (1 - (B * ε ^ 2) ^ 2) * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + (r ^ 2 - ε ^ 2) * B ^ 2)
          ≤ (ε⁻¹ + K' * ε ^ 2) ^ 2 := by
        have := Real.pi_pos
        refine le_of_mul_le_mul_left (a := π) ?_ this
        nlinarith
      have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ε)
      have e5 : ε ^ 2 * (ε⁻¹ + K' * ε ^ 2) ^ 2 = (1 + K' * ε ^ 3) ^ 2 := by field_simp
      have e6 : ε ^ 2 * ((1 - (B * ε ^ 2) ^ 2) * (ε⁻¹ ^ 2 - r⁻¹ ^ 2 + (r ^ 2 - ε ^ 2) * B ^ 2))
          = (1 - (B * ε ^ 2) ^ 2) *
            (1 - ε ^ 2 * r⁻¹ ^ 2 + ε ^ 2 * ((r ^ 2 - ε ^ 2) * B ^ 2)) := by
        have : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by field_simp
        linear_combination (1 - (B * ε ^ 2) ^ 2) * this
      rwa [e5, e6] at h9
    -- divide the difference by `ε²` and let `ε → 0`
    have step2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 * B ^ 2 - r⁻¹ ^ 2 ≤
        ε ^ 2 * B ^ 2 + B ^ 2 * ε ^ 2 * (1 - ε ^ 2 * r⁻¹ ^ 2 + ε ^ 2 * ((r ^ 2 - ε ^ 2) * B ^ 2))
          + 2 * K' * ε + K' ^ 2 * ε ^ 4 := by
      filter_upwards [step, self_mem_nhdsWithin] with ε h hε
      rw [mem_Ioi] at hε
      refine le_of_mul_le_mul_left (a := ε ^ 2) ?_ (by positivity)
      nlinarith
    have hlim : Tendsto (fun ε : ℝ => ε ^ 2 * B ^ 2 + B ^ 2 * ε ^ 2 *
        (1 - ε ^ 2 * r⁻¹ ^ 2 + ε ^ 2 * ((r ^ 2 - ε ^ 2) * B ^ 2)) + 2 * K' * ε + K' ^ 2 * ε ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ε ^ 2 * B ^ 2 + B ^ 2 * ε ^ 2 *
        (1 - ε ^ 2 * r⁻¹ ^ 2 + ε ^ 2 * ((r ^ 2 - ε ^ 2) * B ^ 2)) + 2 * K' * ε + K' ^ 2 * ε ^ 4 :=
            by
        fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim step2]
  have hlim1 : Tendsto (fun r : ℝ => r ^ 2 * B ^ 2) (𝓝[<] 1) (𝓝 (B ^ 2)) := by
    have : Continuous fun r : ℝ => r ^ 2 * B ^ 2 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun r : ℝ => r⁻¹ ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have : ContinuousAt (fun r : ℝ => r⁻¹ ^ 2) 1 := (continuousAt_inv₀ one_ne_zero).pow 2
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hlim1 hlim2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr using main r hr)
  exact (sq_le_one_iff₀ hB0).1 this

/-- An injective holomorphic function has nonzero derivative. -/
lemma deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) {a : ℂ} (ha : a ∈ U) : deriv f a ≠ 0 := by
  intro h0
  have hfa : AnalyticAt ℂ f a := hf.analyticAt (hU.mem_nhds ha)
  have hga : AnalyticAt ℂ (fun z => f z - f a) a := hfa.sub analyticAt_const
  have hnt : analyticOrderAt (fun z => f z - f a) a ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    have : ∀ᶠ z in 𝓝[≠] a, False := by
      filter_upwards [(h.and (hU.mem_nhds ha)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with z hz hne
      exact hne (hinj hz.2 ha (sub_eq_zero.1 hz.1))
    exact this.exists.elim fun _ h => h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hnt
  obtain ⟨g, hg, hg0, hfg⟩ := (hga.analyticOrderAt_eq_natCast (n := n)).1 hn.symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this; exact hg0 this.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt (fun z => (z - a) ^ 1 • g z) (g a) a := by
      have := ((hasDerivAt_id' a).sub_const a).fun_mul hg.differentiableAt.hasDerivAt
      simpa using this
    have h2 : HasDerivAt (fun z => f z - f a) (g a) a := h1.congr_of_eventuallyEq hfg
    have h3 := (hfa.differentiableAt.hasDerivAt.sub_const (f a)).unique h2
    exact hg0 (h3 ▸ h0)
  have hn2 : 1 < n := by omega
  -- an `n`-th root of `f - f a`
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g a) (Nat.pos_of_ne_zero hn0)
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hc; exact hg0 hc.symm
  let k : ℂ → ℂ := fun z => (z - a) * (c * (g z / g a) ^ ((n : ℂ)⁻¹))
  have hk1 : AnalyticAt ℂ (fun z => c * (g z / g a) ^ ((n : ℂ)⁻¹)) a :=
    analyticAt_const.mul ((hg.div analyticAt_const hg0).cpow analyticAt_const (by simp [hg0]))
  have hkd : HasStrictDerivAt k c a := by
    have h1 : AnalyticAt ℂ k a := (analyticAt_id.sub analyticAt_const).mul hk1
    have h2 : HasDerivAt k c a := by
      have := ((hasDerivAt_id' a).sub_const a).fun_mul hk1.differentiableAt.hasDerivAt
      simpa [k, hg0] using this
    rw [← h2.deriv]; exact h1.hasStrictDerivAt
  have hkn : ∀ᶠ z in 𝓝 a, k z ^ n = f z - f a := by
    filter_upwards [hfg] with z hz
    rw [hz]; simp only [k]
    rw [mul_pow, mul_pow, hc, ← Complex.cpow_nat_mul, mul_inv_cancel₀ (by exact_mod_cast hn0),
      Complex.cpow_one, smul_eq_mul, mul_div_cancel₀ _ hg0]
  have hopen := hkd.map_nhds_eq hc0
  have hk0 : k a = 0 := by simp [k]
  rw [hk0] at hopen
  have hV : k '' ({z | k z ^ n = f z - f a} ∩ U) ∈ 𝓝 (0 : ℂ) := by
    rw [← hopen]; exact image_mem_map (inter_mem hkn (hU.mem_nhds ha))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  set ζ := Complex.exp (2 * π * I / n)
  have hu : ((δ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hζu : ζ * ((δ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_mul, hζ.norm'_eq_one hn0, one_mul]
    exact mem_ball_zero_iff.1 hu
  obtain ⟨x, hx, hxu⟩ := hball hu
  obtain ⟨y, hy, hyu⟩ := hball hζu
  have hxy : f x = f y := by
    have h1 := hx.1; have h2 := hy.1
    simp only [mem_ofPred_eq] at h1 h2
    rw [hxu] at h1; rw [hyu, mul_pow, hζ.pow_eq_one, one_mul, h1] at h2
    exact sub_left_injective h2
  have := hinj hx.2 hy.2 hxy
  rw [this, hyu] at hxu
  have hδ0 : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (δ / 2 : ℝ) ≠ 0)
  exact hζ.ne_one hn2 (mul_right_cancel₀ hδ0 (by rw [hxu, one_mul]))

/-- Holomorphic logarithm on the unit disk. -/
lemma exists_log {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) :
    ∃ l : ℂ → ℂ,
      l 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt l (deriv q z / q z) z) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (l z) = q z / q 0 :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨l, hl⟩ := ((hq.deriv isOpen_ball).div hq h0).isExactOn_ball
  refine ⟨fun z => l z - l 0, sub_self _, fun z hz => (hl z hz).sub_const _, fun z hz => ?_⟩
  have hd :
    ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => q w * Complex.exp (-(l w - l 0))) 0 w :=
    by
    intro w hw
    have h1 :=
      (hq.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul
        ((hl w hw).sub_const (l 0)).neg.cexp
    have hw0 := h0 w hw
    convert h1 using 1
    simp only [Pi.div_apply]
    field_simp; ring
  have hcon : q z * Complex.exp (-(l z - l 0)) = q 0 * Complex.exp (-(l 0 - l 0)) :=
    by
    refine
      (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz
        h00
    rw [fderivWithin_of_isOpen isOpen_ball hw, (hd w hw).hasFDerivAt.fderiv]
    ext; simp
  rw [sub_self, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg] at hcon
  rw [← hcon]
  field_simp [Complex.exp_ne_zero, h0 z hz]

/-- **Bieberbach's theorem** `|a₂| ≤ 2`, in the form `|f''(0)| ≤ 4 |f'(0)|`. -/
theorem second_coeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0
    1)) :
    ‖deriv (deriv f) 0‖ ≤ 4 * ‖deriv f 0‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h01 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hf' := deriv_ne_zero_of_injOn isOpen_ball hf hinj h00
  set q := dslope f 0 with hqdef
  have hq : DifferentiableOn ℂ q (ball 0 1) := (differentiableOn_dslope h01).2 hf
  have hq0 : q 0 = deriv f 0 := dslope_same f 0
  have hfq : ∀ z, f z = f 0 + z * q z := fun z => by
    have := sub_smul_dslope f 0 z
    simp only [sub_zero, smul_eq_mul] at this
    rw [hqdef, this]; ring
  have hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz h
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hf' (hq0 ▸ h)
    · exact hz0 (hinj hz h00 (by rw [hfq z, h, mul_zero, add_zero]))
  have hf2 : deriv (deriv f) 0 = 2 * deriv q 0 := by
    have h1 : deriv f =ᶠ[𝓝 0] fun z => q z + z * deriv q z := by
      filter_upwards [h01] with z hz
      have h2 : HasDerivAt (fun z => f 0 + z * q z) (1 * q z + z * deriv q z) z :=
        ((hasDerivAt_id' z).fun_mul (hq.differentiableAt (isOpen_ball.mem_nhds
            hz)).hasDerivAt).const_add _
      rw [show f = fun z => f 0 + z * q z from funext hfq, h2.deriv, one_mul]
    rw [h1.deriv_eq]
    have h3 := (hq.differentiableAt h01).hasDerivAt.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul
      ((hq.deriv isOpen_ball).differentiableAt h01).hasDerivAt)
    rw [h3.deriv]; ring
  obtain ⟨l, hl0, hl, hle⟩ := exists_log hq hqne
  -- `E = exp(-l/2)`, `1/h(z) = E(z²)/z`
  set E : ℂ → ℂ := fun w => Complex.exp (-(l w) / 2) with hE
  have hEd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt E (E w * (-(deriv q w / q w) / 2)) w := fun w hw =>
    ((hl w hw).fun_neg.div_const 2).cexp
  have hE0 : E 0 = 1 := by simp [hE, hl0]
  have hEdiff : DifferentiableOn ℂ E (ball 0 1) := fun w hw =>
    (hEd w hw).differentiableAt.differentiableWithinAt
  set E₁ := dslope E 0 with hE₁
  have hE₁d : DifferentiableOn ℂ E₁ (ball 0 1) := (differentiableOn_dslope h01).2 hEdiff
  have hEE : ∀ w, E w = 1 + w * E₁ w := fun w => by
    have := sub_smul_dslope E 0 w
    simp only [sub_zero, smul_eq_mul] at this
    rw [hE₁, this, hE0]; ring
  have hE₁0 : E₁ 0 = -(deriv q 0 / q 0) / 2 := by
    rw [hE₁, dslope_same, (hEd 0 h00).deriv, hE0, one_mul]
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  let φ : ℂ → ℂ := fun z => z * E₁ (z ^ 2)
  have hcomp : DifferentiableOn ℂ (fun z => E₁ (z ^ 2)) (ball 0 1) :=
    hE₁d.comp (by fun_prop) hsq
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := differentiableOn_id.mul hcomp
  have hφ0 : deriv φ 0 = -(deriv q 0 / q 0) / 2 := by
    have := (hasDerivAt_id' (0 : ℂ)).fun_mul (hcomp.differentiableAt h01).hasDerivAt
    simp only [φ]
    rw [this.deriv]; simp [hE₁0]
  have hG : ∀ z, z ≠ 0 → z⁻¹ + φ z = z⁻¹ * E (z ^ 2) := fun z hz => by
    rw [hEE]; simp only [φ]; field_simp
  have hG2 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, (z⁻¹ * E (z ^ 2)) ^ 2 * (f (z ^ 2) - f 0) = q 0 := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have h1 : E (z ^ 2) ^ 2 * Complex.exp (l (z ^ 2)) = 1 := by
      rw [hE, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast; ring
    rw [hle _ (hsq z hz.1)] at h1
    have hq00 := hqne 0 h00
    rw [hfq (z ^ 2)]
    field_simp at h1 ⊢
    linear_combination z ^ 2 * h1
  have hinjG : InjOn (fun z => z⁻¹ + φ z) (ball 0 1 \ {0}) := by
    intro z hz w hw hzw
    have hz0 : z ≠ 0 := hz.2
    have hw0 : w ≠ 0 := hw.2
    simp only [hG z hz0, hG w hw0] at hzw
    have h1 := hG2 z hz
    have h2 := hG2 w hw
    have hEz : z⁻¹ * E (z ^ 2) ≠ 0 := mul_ne_zero (inv_ne_zero hz0) (Complex.exp_ne_zero _)
    rw [hzw, ← h2] at h1
    rw [hzw] at hEz
    have h3 := sub_left_injective (mul_left_cancel₀ (pow_ne_zero 2 hEz) h1)
    have h4 : z ^ 2 = w ^ 2 := hinj (hsq z hz.1) (hsq w hw.1) h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact h
    · exfalso
      rw [h, neg_sq, inv_neg, neg_mul] at hzw
      exact hEz (self_eq_neg.1 hzw.symm)
  have hmain := norm_deriv_le_one hφ hinjG
  rw [hφ0, norm_div, norm_neg, norm_div, hq0] at hmain
  rw [hf2, norm_mul]
  have hpos : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hf'
  simp only [Complex.norm_ofNat] at hmain ⊢
  rw [div_div, div_le_one (by positivity)] at hmain
  linarith

/-- The invariant form of Bieberbach's theorem. -/
theorem pre_schwarzian {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1))
    {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(1 - ‖a‖ ^ 2 : ℝ) * (deriv (deriv f) a / deriv f a) - 2 * conj a‖ ≤ 4 := by
  have hs : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 + conj a * z ≠ 0 := by
    intro z hz h
    rw [mem_ball_zero_iff] at hz
    have : ‖conj a * z‖ = 1 := by
      rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, RCLike.norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg z]
  let T : ℂ → ℂ := fun z => (z + a) / (1 + conj a * z)
  have hTd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt T ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2) z := by
    intro z hz
    have h1 := ((hasDerivAt_id' z).add_const a).fun_div
      (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) (hden z hz)
    convert h1 using 1
    have : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [this]; ring
  have hTm : ∀ z ∈ ball (0 : ℂ) 1, T z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hz' := mem_ball_zero_iff.1 hz
    rw [mem_ball_zero_iff]
    simp only [T]
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hden z hz)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_pos hs (by nlinarith [norm_nonneg z])
    linarith
  have hTi : InjOn T (ball 0 1) := by
    intro z hz w hw h
    simp only [T] at h
    rw [div_eq_div_iff (hden z hz) (hden w hw)] at h
    have h2 : (z - w) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [this]; linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by exact_mod_cast hs.ne'))
  have hT0 : T 0 = a := by simp [T]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h01 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hFd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (f ∘ T)
      (deriv f (T z) * ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2)) z := fun z hz =>
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hTm z hz))).hasDerivAt).comp z (hTd z hz)
  have hB := second_coeff (f := f ∘ T) (fun z hz =>
    (hFd z hz).differentiableAt.differentiableWithinAt)
    (hinj.comp hTi hTm)
  have hF' : deriv (f ∘ T) =ᶠ[𝓝 0]
      fun z => deriv f (T z) * ((1 - ‖a‖ ^ 2 : ℝ) / (1 + conj a * z) ^ 2) := by
    filter_upwards [h01] with z hz using (hFd z hz).deriv
  have hF1 : deriv (f ∘ T) 0 = deriv f a * (1 - ‖a‖ ^ 2 : ℝ) := by
    rw [(hFd 0 h00).deriv, hT0]; simp
  have hF2 : deriv (deriv (f ∘ T)) 0 = (1 - ‖a‖ ^ 2 : ℝ) *
      ((1 - ‖a‖ ^ 2 : ℝ) * deriv (deriv f) a - 2 * conj a * deriv f a) := by
    rw [hF'.deriv_eq]
    have hfa : HasDerivAt (deriv f) (deriv (deriv f) a) (T 0) := by
      rw [hT0]
      exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds ha')).hasDerivAt
    have h1 := hfa.comp 0 (hTd 0 h00)
    have h2 := (hasDerivAt_const (0 : ℂ) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)).fun_div
      ((((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1).fun_pow 2) (by simp)
    have h3 := h1.fun_mul h2
    simp only [Function.comp_apply] at h3
    rw [h3.deriv, hT0]; simp; ring
  rw [hF1, hF2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at hB
  have hfa0 := deriv_ne_zero_of_injOn isOpen_ball hf hinj ha'
  have hfp : 0 < ‖deriv f a‖ := norm_pos_iff.2 hfa0
  have e : (1 - ‖a‖ ^ 2 : ℝ) * (deriv (deriv f) a / deriv f a) - 2 * conj a
      = ((1 - ‖a‖ ^ 2 : ℝ) * deriv (deriv f) a - 2 * conj a * deriv f a) / deriv f a := by
    field_simp
  rw [e, norm_div, div_le_iff₀ hfp]
  refine le_of_mul_le_mul_left ?_ hs
  linarith

/-- **Koebe distortion theorem.** -/
theorem distortion {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ ≤ ‖deriv f 0‖ * (1 + ‖z‖) / (1 - ‖z‖) ^ 3 ∧
      ‖deriv f 0‖ * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf'd := hf.deriv isOpen_ball
  have hne := fun w (hw : w ∈ ball (0 : ℂ) 1) => deriv_ne_zero_of_injOn isOpen_ball hf hinj hw
  obtain ⟨l, hl0, hl, hle⟩ := exists_log hf'd hne
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  set e : ℂ := z / r with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact div_self hr0.ne'
  have hze : (r : ℂ) * e = z := by
    rw [he]; field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr0.ne']
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * e ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hz
  -- derivative of `Re l` along the radius
  let u : ℝ → ℝ := fun t => (l (t * e)).re
  let d : ℝ → ℝ := fun t => (deriv (deriv f) (t * e) / deriv f (t * e) * e).re
  have hu : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt u (d t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e
    have h2 := (hl _ (hmem t ht)).comp t h1
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2)
  have hd : ∀ t ∈ Icc (0 : ℝ) r, |(1 - t ^ 2) * d t - 2 * t| ≤ 4 := by
    intro t ht
    have h1 := pre_schwarzian hf hinj (mem_ball_zero_iff.1 (hmem t ht))
    have h2 : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [h2] at h1
    have h3 : (1 - t ^ 2) * d t - 2 * t = (((1 - t ^ 2 : ℝ) *
        (deriv (deriv f) (t * e) / deriv f (t * e)) - 2 * conj ((t : ℂ) * e)) * e).re := by
      have h4 : conj ((t : ℂ) * e) * e = (t : ℂ) := by
        rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj e), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, he1]; simp
      have h5 : ((1 - t ^ 2 : ℝ) * (deriv (deriv f) (t * e) / deriv f (t * e)) -
          2 * conj ((t : ℂ) * e)) * e =
          (1 - t ^ 2 : ℝ) * (deriv (deriv f) (t * e) / deriv f (t * e) * e) -
            ((2 * t : ℝ) : ℂ) := by
        push_cast; linear_combination (-2) * h4
      rw [h5, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [h3]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, he1, mul_one]; exact h1
  have hr01 : ∀ t ∈ Icc (0 : ℝ) r, 0 < 1 - t ∧ 0 < 1 + t := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hexp : ‖deriv f z‖ = ‖deriv f 0‖ * Real.exp (u r) := by
    have := hle z (mem_ball_zero_iff.2 hz)
    have h5 : ‖Complex.exp (l z)‖ = ‖deriv f z / deriv f 0‖ := by rw [this]
    rw [Complex.norm_exp, norm_div] at h5
    simp only [u]; rw [hze, h5]
    field_simp [norm_ne_zero_iff.2 (hne 0 h00)]
  have hu0 : u 0 = 0 := by simp [u, hl0]
  have hrm : r ∈ Icc (0 : ℝ) r := ⟨hr0.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, hr0.le⟩
  have hfp : 0 ≤ ‖deriv f 0‖ := norm_nonneg _
  constructor
  · -- `log (1+t) - 3 log (1-t) - u` is monotone
    have hmono : MonotoneOn (fun t => Real.log (1 + t) - 3 * Real.log (1 - t) - u t) (Icc 0 r) := by
      have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt
          (fun t => Real.log (1 + t) - 3 * Real.log (1 - t) - u t)
          (1 / (1 + t) - 3 * (-1 / (1 - t)) - d t) t := fun t ht =>
        ((((hasDerivAt_id' t).const_add 1).log (hr01 t ht).2.ne').fun_sub
          ((((hasDerivAt_id' t).const_sub 1).log (hr01 t ht).1.ne').const_mul 3)).fun_sub (hu t ht)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hD t ht').deriv]
      obtain ⟨h1, h2⟩ := hr01 t ht'
      have h3 := (abs_le.1 (hd t ht')).2
      have : 1 / (1 + t) - 3 * (-1 / (1 - t)) - d t
          = (4 + 2 * t - (1 - t ^ 2) * d t) / ((1 + t) * (1 - t)) := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    have h6 := hmono h0m hrm hr0.le
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, hu0] at h6
    obtain ⟨h1, h2⟩ := hr01 r hrm
    rw [hexp, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hfp
    rw [← Real.exp_log h2, ← Real.exp_log (pow_pos h1 3), ← Real.exp_sub, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  · have hmono : MonotoneOn (fun t => u t - (Real.log (1 - t) - 3 * Real.log (1 + t)))
        (Icc 0 r) := by
      have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt
          (fun t => u t - (Real.log (1 - t) - 3 * Real.log (1 + t)))
          (d t - (-1 / (1 - t) - 3 * (1 / (1 + t)))) t := fun t ht =>
        (hu t ht).fun_sub ((((hasDerivAt_id' t).const_sub 1).log (hr01 t ht).1.ne').fun_sub
          ((((hasDerivAt_id' t).const_add 1).log (hr01 t ht).2.ne').const_mul 3))
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          fun t ht => ?_
      have ht' := interior_subset ht
      rw [(hD t ht').deriv]
      obtain ⟨h1, h2⟩ := hr01 t ht'
      have h3 := (abs_le.1 (hd t ht')).1
      have : d t - (-1 / (1 - t) - 3 * (1 / (1 + t)))
          = ((1 - t ^ 2) * d t + 4 - 2 * t) / ((1 + t) * (1 - t)) := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    have h6 := hmono h0m hrm hr0.le
    simp only [add_zero, sub_zero, Real.log_one, mul_zero, hu0] at h6
    obtain ⟨h1, h2⟩ := hr01 r hrm
    rw [hexp, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hfp
    rw [← Real.exp_log h1, ← Real.exp_log (pow_pos h2 3), ← Real.exp_sub, Real.log_pow]
    exact Real.exp_le_exp.2 (by push_cast; linarith)

/-- **Koebe growth theorem**, upper bound. -/
theorem growth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 2 :=
  by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht =>
    by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg z, ht.2]
  have hd :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s * z) - f 0) (deriv f (t * z) * z) t :=
    by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    exact
      ((hf.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt.comp t
            h1).sub_const
        _
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ‖z‖ := fun t ht => by
    nlinarith [norm_nonneg z, ht.2, ht.1]
  have hB :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => ‖deriv f 0‖ * (s * ‖z‖) / (1 - s * ‖z‖) ^ 2)
        (‖deriv f 0‖ * (1 + t * ‖z‖) / (1 - t * ‖z‖) ^ 3 * ‖z‖) t :=
    by
    intro t ht
    have hp := (hpos t ht).ne'
    have h1 :=
      (((hasDerivAt_id' t).mul_const ‖z‖).const_mul ‖deriv f 0‖).fun_div
        ((((hasDerivAt_id' t).mul_const ‖z‖).const_sub 1).fun_pow 2) (pow_ne_zero 2 hp)
    convert h1 using 1
    field_simp; ring
  have h :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := (0 : ℝ)) (b := 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (B := fun s : ℝ =>
      ‖deriv f 0‖ * (s * ‖z‖) / (1 - s * ‖z‖) ^ 2) (by simp)
      (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht => ?_)
      (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · have ht' := Ico_subset_Icc_self ht
    have h1 := (distortion hf hinj (mem_ball_zero_iff.1 (hmem t ht'))).1
    have h2 : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht'.1]
    rw [h2] at h1
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end MLC.Koebe
