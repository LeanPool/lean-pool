/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatFourier
public import LeanPool.C187.C187KatoPhysicalRows
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# C187 Pass B: physical free resolvent multiplier

The resolvent kernel defined by discounting the exact configuration heat density
has the Fourier multiplier of the inverse of the shifted free kinetic operator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace C187.PassB

attribute [local irreducible] configFreeDensity

private lemma configFreeDensity_sub {L : ℕ} (t : ℝ) (a x : KatoConfiguration L) :
    configFreeDensity t a x = configFreeDensity t 0 (x - a) := by
  simp only [configFreeDensity]
  apply congrArg ENNReal.ofReal
  apply Finset.prod_congr rfl
  intro i _
  change gaussianPDFReal (a i).1 t.toNNReal (x i).1 *
      gaussianPDFReal (a i).2 t.toNNReal (x i).2 =
    gaussianPDFReal 0 t.toNNReal ((x i).1 - (a i).1) *
      gaussianPDFReal 0 t.toNNReal ((x i).2 - (a i).2)
  simp only [gaussianPDFReal, sub_zero]

theorem configFreeResolventKernel_sub {L : ℕ} (rate : ℝ) (a x : KatoConfiguration L) :
    configFreeResolventKernel rate (a, x) = configFreeResolventKernel rate (0, x - a) := by
  unfold configFreeResolventKernel discountedHeatKernel
  apply lintegral_congr
  intro t
  exact congrArg (fun z => ENNReal.ofReal (Real.exp (-rate * t)) * z)
    (configFreeDensity_sub t a x)

private noncomputable def discountedCenteredHeat {L : ℕ} (rate : ℝ)
    (p : ℝ × KatoConfiguration L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-rate * p.1)) * configFreeDensity p.1 0 p.2

private theorem measurable_discountedCenteredHeat {L : ℕ} (rate : ℝ) :
    Measurable (discountedCenteredHeat (L := L) rate) := by
  have hd : Measurable (fun p : ℝ × KatoConfiguration L => configFreeDensity p.1 0 p.2) :=
    (measurable_configFreeDensity L).comp (show Measurable
      (fun p : ℝ × KatoConfiguration L => (p.1, (0 : KatoConfiguration L), p.2)) by fun_prop)
  exact (show Measurable (fun p : ℝ × KatoConfiguration L =>
    ENNReal.ofReal (Real.exp (-rate * p.1))) by fun_prop).mul hd

private theorem lintegral_discountedCenteredHeat_ne_top {L : ℕ} {rate : ℝ} (hrate : 0 < rate) :
    (∫⁻ p, discountedCenteredHeat (L := L) rate p
      ∂(volume.restrict (Ioi (0 : ℝ))).prod volume) ≠ ∞ := by
  let τ := volume.restrict (Ioi (0 : ℝ))
  rw [lintegral_prod _ (measurable_discountedCenteredHeat rate).aemeasurable]
  have hred : (∫⁻ t, ∫⁻ x, discountedCenteredHeat (L := L) rate (t, x) ∂volume ∂τ) =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-rate * t)) ∂τ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hm : Measurable (configFreeDensity t (0 : KatoConfiguration L)) :=
      (measurable_configFreeDensity L).comp (show Measurable
        (fun x : KatoConfiguration L => (t, (0 : KatoConfiguration L), x)) by fun_prop)
    have hmass : (∫⁻ x, configFreeDensity t (0 : KatoConfiguration L) x) = 1 := by
      have hset := withDensity_apply (μ := (volume : Measure (KatoConfiguration L)))
        (configFreeDensity t 0) MeasurableSet.univ
      rw [Measure.restrict_univ, ← configFreeLaw_eq_density _ ht, measure_univ] at hset
      exact hset.symm
    change (∫⁻ x : KatoConfiguration L,
      ENNReal.ofReal (Real.exp (-rate * t)) * configFreeDensity t 0 x) = _
    rw [lintegral_const_mul _ hm, hmass, mul_one]
  have hdiscount : Integrable (fun t : ℝ => Real.exp (-rate * t)) τ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) _
  rw [hred, ← ofReal_integral_eq_lintegral_ofReal hdiscount
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- The centered discounted kernel in Euclidean labeled coordinates. -/
noncomputable def centeredFreeResolventDensity (L : ℕ) (rate : ℝ) :
    KatoEuclideanConfiguration L → ℂ := fun z =>
  Complex.ofReal (configFreeResolventKernel rate
    ((0 : KatoConfiguration L), (katoEuclideanEquiv L).symm z)).toReal

private lemma centeredResolvent_apply {L : ℕ} (rate : ℝ) (x : KatoConfiguration L) :
    configFreeResolventKernel rate (0, x) =
      ∫⁻ t in Ioi (0 : ℝ), discountedCenteredHeat rate (t, x) :=
  rfl

private lemma centeredFreeResolventDensity_apply {L : ℕ} (rate : ℝ)
    (z : KatoEuclideanConfiguration L) :
    centeredFreeResolventDensity L rate z =
      Complex.ofReal (configFreeResolventKernel rate
        ((0 : KatoConfiguration L), (katoEuclideanEquiv L).symm z)).toReal :=
  rfl

attribute [local irreducible] configFreeResolventKernel centeredFreeResolventDensity

theorem integrable_centeredFreeResolventDensity {L : ℕ} {rate : ℝ} (hrate : 0 < rate) :
    Integrable (centeredFreeResolventDensity L rate) := by
  have hm : Measurable (fun x : KatoConfiguration L =>
      configFreeResolventKernel rate (0, x)) :=
    (measurable_configFreeResolventKernel L rate).comp
      (show Measurable (fun x : KatoConfiguration L => ((0 : KatoConfiguration L), x)) by fun_prop)
  have hlin := lintegral_discountedCenteredHeat_ne_top (L := L) hrate
  rw [lintegral_prod_symm' _ (measurable_discountedCenteredHeat rate)] at hlin
  simp_rw [← centeredResolvent_apply] at hlin
  have hi : Integrable (fun x : KatoConfiguration L =>
      (configFreeResolventKernel rate (0, x)).toReal) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hlin
  have hiC : Integrable (fun x : KatoConfiguration L =>
      Complex.ofReal (configFreeResolventKernel rate (0, x)).toReal) := hi.ofReal
  have hcomp := (volume_preserving_katoEuclideanEquiv L).symm.integrable_comp_of_integrable hiC
  exact hcomp.congr (ae_of_all _ fun z => (centeredFreeResolventDensity_apply rate z).symm)

theorem fourier_configFreeResolventKernel_zero {L : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (ξ : KatoEuclideanConfiguration L) :
    𝓕 (centeredFreeResolventDensity L rate) ξ =
      (Complex.ofReal (rate + 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2))⁻¹ := by
  let e := katoEuclideanEquiv L
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  let d (t : ℝ) (x : KatoConfiguration L) := configFreeDensity t 0 x
  let ρ := discountedCenteredHeat (L := L) rate
  let phase (z : KatoEuclideanConfiguration L) :=
    Complex.exp (Complex.ofReal (-2 * Real.pi * ⟪z, ξ⟫) * Complex.I)
  let f (p : ℝ × KatoConfiguration L) :=
    phase (e p.2) * ((ρ p).toReal : ℂ)
  let k : ℝ := 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hρm : Measurable ρ := measurable_discountedCenteredHeat rate
  have hρfinite (p : ℝ × KatoConfiguration L) : ρ p ≠ ∞ := by
    unfold ρ discountedCenteredHeat
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (configFreeDensity_lt_top p.1 0 p.2).ne
  have hlin : (∫⁻ p, ρ p ∂τ.prod volume) ≠ ∞ :=
    lintegral_discountedCenteredHeat_ne_top hrate
  have hρi : Integrable (fun p => (ρ p).toReal) (τ.prod volume) :=
    integrable_toReal_of_lintegral_ne_top hρm.aemeasurable hlin
  have hphase : Measurable phase := by
    unfold phase
    fun_prop
  have hfi : Integrable f (τ.prod volume) := by
    refine hρi.mono' ((hphase.comp (e.measurable.comp measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp hρm.ennreal_toReal)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      change ‖phase (e p.2) * Complex.ofReal ((ρ p).toReal)‖ ≤ (ρ p).toReal
      have hp : ‖phase (e p.2)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hp, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
  have hi : ∀ᵐ x : KatoConfiguration L ∂volume,
      (configFreeResolventKernel rate (0, x)).toReal = ∫ t, (ρ (t, x)).toReal ∂τ := by
    filter_upwards [hρi.prod_left_ae] with x hx
    rw [centeredResolvent_apply]
    change (∫⁻ t, ρ (t, x) ∂τ).toReal = _
    have hρeq (t : ℝ) : ENNReal.ofReal (ρ (t, x)).toReal = ρ (t, x) :=
      ENNReal.ofReal_toReal (hρfinite (t, x))
    have hr := ofReal_integral_eq_lintegral_ofReal hx
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    simp only [hρeq] at hr
    rw [← hr, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  have hfiber (t : ℝ) (ht : 0 < t) :
      (∫ x, f (t, x)) = (Real.exp (-rate * t) : ℂ) * Complex.exp (Complex.ofReal (-k * t)) := by
    have heq := fourier_configFreeDensity_zero ht ξ
    rw [Real.fourier_eq'] at heq
    let g (z : KatoEuclideanConfiguration L) := phase z * ((d t (e.symm z)).toReal : ℂ)
    change (∫ z, g z) = _ at heq
    rw [← (volume_preserving_katoEuclideanEquiv L).integral_comp' g] at heq
    have harg : -2 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 = -k * t := by
      dsimp [k]
      ring
    change (∫ x : KatoConfiguration L,
      phase (e x) * Complex.ofReal ((d t (e.symm (e x))).toReal)) = _ at heq
    simp only [MeasurableEquiv.symm_apply_apply] at heq
    have hrew (x : KatoConfiguration L) :
        f (t, x) = (Real.exp (-rate * t) : ℂ) * (phase (e x) * ((d t x).toReal : ℂ)) := by
      simp only [f, ρ, discountedCenteredHeat, d, ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (Real.exp_pos _).le,
        Complex.ofReal_mul]
      ring
    calc
      _ = ∫ x, (Real.exp (-rate * t) : ℂ) * (phase (e x) * ((d t x).toReal : ℂ)) :=
        integral_congr_ae (ae_of_all _ hrew)
      _ = _ := by rw [integral_const_mul, heq, harg]
  rw [Real.fourier_eq']
  let F (z : KatoEuclideanConfiguration L) :=
    phase z * ((configFreeResolventKernel rate (0, e.symm z)).toReal : ℂ)
  simp_rw [centeredFreeResolventDensity_apply]
  change (∫ z, F z) = _
  rw [← (volume_preserving_katoEuclideanEquiv L).integral_comp' F]
  calc
    _ = ∫ x, ∫ t, f (t, x) ∂τ := by
      apply integral_congr_ae
      filter_upwards [hi] with x hx
      change phase (e x) * ((configFreeResolventKernel rate (0, e.symm (e x))).toReal : ℂ) = _
      simp only [MeasurableEquiv.symm_apply_apply, hx, f, integral_const_mul]
      apply congrArg (fun z : ℂ => phase (e x) * z)
      exact (integral_ofReal (𝕜 := ℂ) (μ := τ) (f := fun t => (ρ (t, x)).toReal)).symm
    _ = ∫ t, ∫ x, f (t, x) ∂volume ∂τ := (integral_integral_swap hfi).symm
    _ = ∫ t, Complex.exp ((-(↑(rate + k) : ℂ)) * (t : ℂ)) ∂τ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hfiber t ht, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      have h : (-(↑(rate + k) : ℂ)).re < 0 := by
        simp only [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
        dsimp [k]
        positivity
      change (∫ t in Ioi (0 : ℝ), Complex.exp (-(↑(rate + k) : ℂ) * (t : ℂ))) = _
      rw [integral_exp_mul_complex_Ioi h]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
      rfl

end C187.PassB
