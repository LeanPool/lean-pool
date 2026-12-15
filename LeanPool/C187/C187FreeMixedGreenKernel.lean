/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeSquaredReal

/-! The mixed real pairing of the physical discounted Gaussian Green kernel. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "cfgVolume" => (volume : Measure X)
local notation "cfgProduct" => (Measure.prod cfgVolume cfgVolume)
local notation "RealConfig" => Lp ℝ 2 cfgVolume
local notation "ComplexConfig" => Lp ℂ 2 cfgVolume

/-- Every row of the physical discounted Gaussian kernel has mass `rate⁻¹`. -/
theorem lintegral_configFreeResolventKernel_row {rate : ℝ} (hrate : 0 < rate)
    (a : X) : (∫⁻ y, configFreeResolventKernel rate (a, y) ∂cfgVolume) =
    ENNReal.ofReal (rate⁻¹) := by
  have hrow := discountedHeatKernel_weighted_row (μ := cfgVolume)
    (W := fun _ : X ↦ (1 : ℝ≥0∞)) measurable_const
    (measurable_configFreeDensity L) rate a
  have hmass (t : ℝ) (ht : 0 < t) : (∫⁻ y, configFreeDensity t a y ∂cfgVolume) = 1 := by
    have hset := withDensity_apply (μ := cfgVolume) (configFreeDensity t a) MeasurableSet.univ
    rw [Measure.restrict_univ, ← configFreeLaw_eq_density a ht, measure_univ] at hset
    exact hset.symm
  have hdisc := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) *
        ∫⁻ y, configFreeDensity t a y ∂cfgVolume := by
      simpa only [configFreeResolventKernel, one_mul] using hrow
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hmass t ht, mul_one]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hdisc
        (ae_of_all _ fun t ↦ (Real.exp_pos (-rate * t)).le),
        integral_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- The row kernel is finite almost everywhere, including when its diagonal is singular. -/
theorem ae_configFreeResolventKernel_row_lt_top {rate : ℝ} (hrate : 0 < rate)
    (a : X) : ∀ᵐ y ∂cfgVolume, configFreeResolventKernel rate (a, y) < ∞ := by
  apply ae_lt_top ((measurable_configFreeResolventKernel L rate).comp
    (measurable_const.prodMk measurable_id))
  change (∫⁻ y, configFreeResolventKernel rate (a, y) ∂cfgVolume) ≠ ∞
  rw [lintegral_configFreeResolventKernel_row hrate]
  exact ENNReal.ofReal_ne_top

private theorem integrable_configFreeResolventKernel_inner {rate : ℝ}
    (hrate : 0 < rate) (u v : ComplexConfig) :
    Integrable (fun z : X × X ↦ (configFreeResolventKernel rate z).toReal •
      ⟪u z.1, v z.2⟫_ℂ) cfgProduct := by
  let K : X × X → ℝ≥0∞ := configFreeResolventKernel rate
  let c := ENNReal.ofReal (rate⁻¹)
  let ν := Measure.withDensity cfgProduct K
  have hK : Measurable K := measurable_configFreeResolventKernel L rate
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hrow (x : X) : (∫⁻ y, K (x, y) ∂cfgVolume) = c :=
    lintegral_configFreeResolventKernel_row hrate x
  have hcol (y : X) : (∫⁻ x, K (x, y) ∂cfgVolume) = c := by
    calc
      _ = ∫⁻ x, K (y, x) ∂cfgVolume :=
        lintegral_congr (fun x ↦ configFreeResolventKernel_symmetric rate x y)
      _ = c := hrow y
  have hfst : MeasurePreserving (Prod.fst : X × X → X) ν (c • cfgVolume) :=
    ⟨measurable_fst, by
      ext s hs
      rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs)]
      have hp : Prod.fst ⁻¹' s = s ×ˢ (univ : Set X) := by ext x; simp
      rw [hp, setLIntegral_prod K (hK.aemeasurable.mono_measure Measure.restrict_le_self)]
      simp [hrow]⟩
  have hsnd : MeasurePreserving (Prod.snd : X × X → X) ν (c • cfgVolume) :=
    ⟨measurable_snd, by
      ext s hs
      rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs)]
      have hp : Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s := by ext x; simp
      rw [hp, setLIntegral_prod_symm K (hK.aemeasurable.mono_measure Measure.restrict_le_self)]
      simp [hcol]⟩
  let J : ComplexConfig →L[ℝ] Lp ℂ 2 (c • cfgVolume) := Lp.LpToLpOfMeasureLeSMul hc le_rfl
  let A := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Prod.fst hfst
  let B := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ Prod.snd hsnd
  have hJ (w : ComplexConfig) : J w =ᵐ[c • cfgVolume] w :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hc le_rfl w
  have hA : A (J u) =ᵐ[ν] fun z : X × X ↦ u z.1 :=
    (Lp.coeFn_compMeasurePreserving (J u) hfst).trans (hfst.quasiMeasurePreserving.ae (hJ u))
  have hB : B (J v) =ᵐ[ν] fun z : X × X ↦ v z.2 :=
    (Lp.coeFn_compMeasurePreserving (J v) hsnd).trans (hsnd.quasiMeasurePreserving.ae (hJ v))
  have hfin : ∀ᵐ z ∂cfgProduct, K z < ∞ :=
    (Measure.ae_prod_iff_ae_ae ((hK measurableSet_Iio) :
      MeasurableSet {z | K z < ∞})).mpr
      (ae_of_all _ (ae_configFreeResolventKernel_row_lt_top hrate))
  apply (integrable_withDensity_iff_integrable_smul' hK hfin).mp
  exact (L2.integrable_inner (A (J u)) (B (J v))).congr (by
    filter_upwards [hA, hB] with z hz₁ hz₂
    exact congrArg₂ (inner ℂ) hz₁ hz₂)

private theorem integrable_configFreeResolventKernel_re_inner {rate : ℝ}
    (hrate : 0 < rate) (u v : ComplexConfig) :
    Integrable (fun z : X × X ↦ (configFreeResolventKernel rate z).toReal *
      RCLike.re ⟪u z.1, v z.2⟫_ℂ) cfgProduct := by
  exact (integrable_configFreeResolventKernel_inner hrate u v).re.congr
    (ae_of_all _ fun z ↦ by
      change (((configFreeResolventKernel rate z).toReal : ℂ) *
        ⟪u z.1, v z.2⟫_ℂ).re = _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        RCLike.re_eq_complex_re])

/-- Polarization of the exact physical free quadratic kernel identity. -/
theorem re_inner_configSquaredKineticInvSqrt_eq_kernel {rate : ℝ} (hrate : 0 < rate)
    (f g : ComplexConfig) :
    let S := configKineticInvSqrt L hrate
    RCLike.re ⟪S (S f), g⟫_ℂ =
      ∫ z, (configFreeResolventKernel rate z).toReal *
        RCLike.re ⟪f z.2, g z.1⟫_ℂ ∂cfgProduct := by
  let S := configKineticInvSqrt L hrate
  let k (u v : ComplexConfig) (z : X × X) :=
    (configFreeResolventKernel rate z).toReal * RCLike.re ⟪u z.1, v z.2⟫_ℂ
  have hi (u v : ComplexConfig) : Integrable (k u v) cfgProduct :=
    integrable_configFreeResolventKernel_re_inner hrate u v
  have hdiag (u : ComplexConfig) : ‖S u‖ ^ 2 = ∫ z, k u u z ∂cfgProduct :=
    norm_sq_configKineticInvSqrt_eq_kernel hrate u
  have hswap (u v : ComplexConfig) :
      (∫ z, (configFreeResolventKernel rate z).toReal *
        RCLike.re ⟪u z.2, v z.1⟫_ℂ ∂cfgProduct) = ∫ z, k u v z ∂cfgProduct := by
    rw [← integral_prod_swap (k u v)]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦
      congrArg (fun a : ℝ≥0∞ ↦ a.toReal * RCLike.re ⟪u z.2, v z.1⟫_ℂ)
        (configFreeResolventKernel_symmetric rate z.1 z.2)
  have hsymm : (∫ z, k g f z ∂cfgProduct) = ∫ z, k f g z ∂cfgProduct := by
    rw [← hswap f g]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      dsimp only [k]
      rw [inner_re_symm (g z.1) (f z.2)]
  have hsum : (∫ z, k (f + g) (f + g) z ∂cfgProduct) =
      (∫ z, k f f z ∂cfgProduct) + (∫ z, k f g z ∂cfgProduct) +
        (∫ z, k g f z ∂cfgProduct) + (∫ z, k g g z ∂cfgProduct) := by
    calc
      _ = ∫ z, k f f z + k f g z + k g f z + k g g z ∂cfgProduct := by
        apply integral_congr_ae
        filter_upwards [
          (Measure.quasiMeasurePreserving_fst (μ := cfgVolume) (ν := cfgVolume)).ae
              (Lp.coeFn_add f g),
          (Measure.quasiMeasurePreserving_snd (μ := cfgVolume) (ν := cfgVolume)).ae
              (Lp.coeFn_add f g)]
          with z hz₁ hz₂
        change (f + g) z.1 = f z.1 + g z.1 at hz₁
        change (f + g) z.2 = f z.2 + g z.2 at hz₂
        dsimp only [k]
        rw [hz₁, hz₂]
        simp only [inner_add_left, inner_add_right, map_add]
        ring
      _ = _ := by
        calc
          _ = (∫ z, k f f z + k f g z + k g f z ∂cfgProduct) +
              ∫ z, k g g z ∂cfgProduct :=
            integral_add (((hi f f).add (hi f g)).add (hi g f)) (hi g g)
          _ = (∫ z, k f f z + k f g z ∂cfgProduct) + (∫ z, k g f z ∂cfgProduct) +
              ∫ z, k g g z ∂cfgProduct := by
            exact congrArg (· + ∫ z, k g g z ∂cfgProduct)
              (integral_add ((hi f f).add (hi f g)) (hi g f))
          _ = _ := by
            exact congrArg (fun t => t + (∫ z, k g f z ∂cfgProduct) +
              ∫ z, k g g z ∂cfgProduct) (integral_add (hi f f) (hi f g))
  have hnorm := hdiag (f + g)
  rw [map_add, norm_add_sq (𝕜 := ℂ), hsum, hsymm, ← hdiag f, ← hdiag g] at hnorm
  have hmove := S.adjoint_inner_left g (S f)
  rw [show S.adjoint = S from configKineticInvSqrt_adjoint L hrate] at hmove
  change RCLike.re ⟪S (S f), g⟫_ℂ = _
  rw [hmove, hswap]
  linarith only [hnorm]

/-- The real free resolvent on physical configuration space. -/
noncomputable def configFreeRealResolvent (l : ℕ) {rate : ℝ} (hrate : 0 < rate)
    (f : Lp ℝ 2 (volume : Measure (KatoConfiguration l))) :
    Lp ℝ 2 (volume : Measure (KatoConfiguration l)) :=
  let S := configKineticInvSqrt l hrate
  Complex.reCLM.compLp (S (S (Complex.ofRealCLM.compLp f)))

/-- Complexification of the real resolvent recovers the exact squared free factor. -/
theorem complexify_configFreeRealResolvent {rate : ℝ} (hrate : 0 < rate) (f : RealConfig) :
    let S := configKineticInvSqrt L hrate
    let F : ComplexConfig := Complex.ofRealCLM.compLp f
    (Complex.ofRealCLM.compLp (configFreeRealResolvent L hrate f) : ComplexConfig) = S (S F) := by
  intro S F
  let U := S (S F)
  let v : RealConfig := Complex.reCLM.compLp U
  have hF : ∀ᵐ x ∂cfgVolume, (F x).im = 0 := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    change F x = (f x : ℂ) at hx
    rw [hx, Complex.ofReal_im]
  have hU : ∀ᵐ x ∂cfgVolume, (U x).im = 0 :=
    configSquaredKineticInvSqrt_preserves_real hrate F hF
  change (Complex.ofRealCLM.compLp v : ComplexConfig) = U
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp v, Complex.reCLM.coeFn_compLp U, hU]
    with x hOf hRe him
  change (Complex.ofRealCLM.compLp v : ComplexConfig) x = (v x : ℂ) at hOf
  change v x = (U x).re at hRe
  rw [hOf, hRe]
  exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)

private theorem ae_config_complexLift {f : X → ℝ} (hf : MemLp f 2 cfgVolume) :
    (Complex.ofRealCLM.compLp (hf.toLp f) : ComplexConfig) =ᵐ[cfgVolume]
      fun x ↦ (f x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf.toLp f), hf.coeFn_toLp] with x hx hfx
  simpa only [Complex.ofRealCLM_apply, hfx] using hx

/-- Product integrability for the mixed physical kernel with real square-integrable data. -/
theorem integrable_configFreeResolventKernel_mul {rate : ℝ} (hrate : 0 < rate)
    {f g : X → ℝ} (hf : MemLp f 2 cfgVolume) (hg : MemLp g 2 cfgVolume) :
    Integrable (fun z : X × X ↦ (configFreeResolventKernel rate z).toReal *
      f z.1 * g z.2) cfgProduct := by
  let F : ComplexConfig := Complex.ofRealCLM.compLp (hf.toLp f)
  let G : ComplexConfig := Complex.ofRealCLM.compLp (hg.toLp g)
  apply (integrable_configFreeResolventKernel_re_inner hrate F G).congr
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (μ := cfgVolume) (ν := cfgVolume)).ae
        (ae_config_complexLift hf),
    (Measure.quasiMeasurePreserving_snd (μ := cfgVolume) (ν := cfgVolume)).ae
        (ae_config_complexLift hg)]
    with z hz₁ hz₂
  change F z.1 = (f z.1 : ℂ) at hz₁
  change G z.2 = (g z.2 : ℂ) at hz₂
  rw [hz₁, hz₂]
  simp only [RCLike.inner_apply', RCLike.re_eq_complex_re, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

/-- The real pairing of the squared free inverse factor is the physical
Gaussian-discounted Green pairing, with forcing in the second kernel coordinate. -/
theorem real_inner_configFreeRealResolvent_eq_kernel {rate : ℝ} (hrate : 0 < rate)
    {f g : X → ℝ} (hf : MemLp f 2 cfgVolume) (hg : MemLp g 2 cfgVolume) :
    ⟪configFreeRealResolvent L hrate (hf.toLp f), hg.toLp g⟫_ℝ =
      ∫ z, (configFreeResolventKernel rate z).toReal * g z.1 * f z.2 ∂cfgProduct := by
  let S := configKineticInvSqrt L hrate
  let F : ComplexConfig := Complex.ofRealCLM.compLp (hf.toLp f)
  let G : ComplexConfig := Complex.ofRealCLM.compLp (hg.toLp g)
  let U := S (S F)
  calc
    _ = RCLike.re ⟪U, G⟫_ℂ := by
      change ⟪Complex.reCLM.compLp U, hg.toLp g⟫_ℝ = _
      rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner U G)]
      apply integral_congr_ae
      filter_upwards [Complex.reCLM.coeFn_compLp U, hg.coeFn_toLp,
        ae_config_complexLift hg] with x hU hgx hG
      change (Complex.reCLM.compLp U : RealConfig) x = (U x).re at hU
      change G x = (g x : ℂ) at hG
      rw [hU, hgx, hG]
      simp only [RCLike.inner_apply', RCLike.re_eq_complex_re, Complex.mul_re,
        Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        RCLike.conj_to_real]
    _ = _ := by
      rw [re_inner_configSquaredKineticInvSqrt_eq_kernel hrate F G]
      apply integral_congr_ae
      filter_upwards [
        (Measure.quasiMeasurePreserving_snd (μ := cfgVolume) (ν := cfgVolume)).ae
            (ae_config_complexLift hf),
        (Measure.quasiMeasurePreserving_fst (μ := cfgVolume) (ν := cfgVolume)).ae
            (ae_config_complexLift hg)]
        with z hz₂ hz₁
      change F z.2 = (f z.2 : ℂ) at hz₂
      change G z.1 = (g z.1 : ℂ) at hz₁
      rw [hz₂, hz₁]
      simp only [RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

/-- The mixed Green pairing in the iterated form used by the Brownian Laplace equation. -/
theorem real_inner_configFreeRealResolvent_eq_integral_kernel {rate : ℝ} (hrate : 0 < rate)
    {f g : X → ℝ} (hf : MemLp f 2 cfgVolume) (hg : MemLp g 2 cfgVolume) :
    ⟪configFreeRealResolvent L hrate (hf.toLp f), hg.toLp g⟫_ℝ =
      ∫ x, g x * (∫ y, (configFreeResolventKernel rate (x, y)).toReal * f y ∂cfgVolume)
          ∂cfgVolume := by
  rw [real_inner_configFreeRealResolvent_eq_kernel hrate hf hg,
    integral_prod _ (integrable_configFreeResolventKernel_mul hrate hg hf)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change (∫ y, (configFreeResolventKernel rate (x, y)).toReal * g x * f y ∂cfgVolume) =
      g x * ∫ y, (configFreeResolventKernel rate (x, y)).toReal * f y ∂cfgVolume
    rw [← integral_const_mul (g x) (fun y ↦ (configFreeResolventKernel rate (x, y)).toReal * f y)]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by ring

end C187.PassB
