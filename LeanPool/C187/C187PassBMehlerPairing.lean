/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerIntegral
public import LeanPool.C187.C187KatoPositiveTime

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The invariant Gaussian and the zero-time limit of the exact Pass B kernel. -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

/-- The Gaussian in Eq. (26), with its positive normalization omitted. -/
def invariantWeight (ωx ωy : ℝ) (a : KatoPlane) : ℝ :=
  Real.exp (-(ωx * a.1 ^ 2 + ωy * a.2 ^ 2) / 2)

private theorem axis_eq_gaussianPDFReal {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (a b : ℝ) :
    axis ω t a b = gaussianPDFReal (drift ω t * a) (2 * scale ω t).toNNReal b := by
  have hs := scale_pos hω ht
  unfold axis density gaussianPDFReal
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [show 2 * Real.pi * (2 * scale ω t) = 4 * Real.pi * scale ω t by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = (2 : ℝ) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    show 2 * (2 * scale ω t) = 4 * scale ω t by ring,
    show (b - drift ω t * a) ^ 2 = (drift ω t * a - b) ^ 2 by ring]
  field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private def axisLaw (ω t a : ℝ) : Measure ℝ :=
  gaussianReal (drift ω t * a) (2 * scale ω t).toNNReal

private def displacementLaw (ωx ωy t : ℝ) (a : KatoPlane) : Measure KatoPlane :=
  (axisLaw ωx t a.1).prod (axisLaw ωy t a.2)

/-- The fixed independent standard Gaussian pair for the affine Mehler law. -/
def normalPair : Measure KatoPlane :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure normalPair := by
  unfold normalPair
  infer_instance

/-- The physical Mehler displacement of a fixed standard Gaussian sample. -/
def displace (ωx ωy t : ℝ) (a p : KatoPlane) : KatoPlane :=
  (drift ωx t * a.1 + Real.sqrt (2 * scale ωx t) * p.1,
    drift ωy t * a.2 + Real.sqrt (2 * scale ωy t) * p.2)

private theorem axisLaw_eq_map {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (a : ℝ) :
    axisLaw ω t a = (gaussianReal 0 1).map
      (fun p => drift ω t * a + Real.sqrt (2 * scale ω t) * p) := by
  have hs : 0 ≤ 2 * scale ω t := by positivity [scale_pos hω ht]
  rw [show (fun p : ℝ => drift ω t * a + Real.sqrt (2 * scale ω t) * p) =
    (drift ω t * a + ·) ∘ (Real.sqrt (2 * scale ω t) * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [axisLaw, mul_zero, zero_add, mul_one]
  congr 1
  apply NNReal.eq
  simpa only [Real.coe_toNNReal _ hs, NNReal.coe_mk] using (Real.sq_sqrt hs).symm

private theorem displacementLaw_eq_map {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : KatoPlane) :
    displacementLaw ωx ωy t a = normalPair.map (displace ωx ωy t a) := by
  unfold displacementLaw normalPair
  rw [axisLaw_eq_map hx ht, axisLaw_eq_map hy ht,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

private theorem displacementLaw_eq_density {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : KatoPlane) :
    displacementLaw ωx ωy t a = volume.withDensity
      (fun b => ENNReal.ofReal (kernel ωx ωy t a.1 a.2 b.1 b.2)) := by
  have hv {ω : ℝ} (hω : 0 < ω) : (2 * scale ω t).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity [scale_pos hω ht])).ne'
  rw [displacementLaw, axisLaw, axisLaw, gaussianReal_of_var_ne_zero _ (hv hx),
    gaussianReal_of_var_ne_zero _ (hv hy),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  apply congrArg (Measure.withDensity (volume : Measure KatoPlane))
  funext b
  simp only [kernel, gaussianPDF, axis_eq_gaussianPDFReal hx ht, axis_eq_gaussianPDFReal hy ht,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

private theorem kernel_nonneg (ωx ωy t : ℝ) (a b : KatoPlane) :
    0 ≤ kernel ωx ωy t a.1 a.2 b.1 b.2 := by
  unfold kernel axis density
  positivity

/-- The literal endpoint convolution is expectation under a fixed pair of standard
Gaussians after the time-dependent affine displacement. -/
theorem applyKernel_eq_expectation {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {f : KatoPlane → ℝ} (hf : Measurable f) (a : KatoPlane) :
    applyKernel ωx ωy f t a.1 a.2 =
      ∫ p, f (displace ωx ωy t a p) ∂normalPair := by
  calc
    _ = ∫ p, f p ∂displacementLaw ωx ωy t a := by
      rw [displacementLaw_eq_density hx hy ht,
        integral_withDensity_eq_integral_toReal_smul (by unfold kernel axis density; fun_prop)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [applyKernel, ENNReal.toReal_ofReal (kernel_nonneg ωx ωy t a _), smul_eq_mul]
    _ = _ := by
      rw [displacementLaw_eq_map hx hy ht,
        integral_map (by unfold displace; fun_prop) hf.aestronglyMeasurable]

/-- The normalized positive-time convolution preserves a uniform absolute bound. -/
theorem norm_applyKernel_le {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {f : KatoPlane → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M)
    (a : KatoPlane) : ‖applyKernel ωx ωy f t a.1 a.2‖ ≤ M := by
  rw [applyKernel_eq_expectation hx hy ht hf a]
  simpa using (norm_integral_le_of_norm_le_const
    (μ := normalPair) (f := fun p => f (displace ωx ωy t a p)) (ae_of_all _ fun p => hM _))

/-- The literal kernel tends to its initial value for bounded continuous endpoint data. -/
theorem tendsto_applyKernel_of_bounded_continuous {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {f : KatoPlane → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M)
    (a : KatoPlane) : Tendsto (fun t => applyKernel ωx ωy f t a.1 a.2)
      (𝓝[>] (0 : ℝ)) (𝓝 (f a)) := by
  have hchange : (fun t => applyKernel ωx ωy f t a.1 a.2) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => ∫ p, f (displace ωx ωy t a p) ∂normalPair := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact applyKernel_eq_expectation hx hy ht hf.measurable a
  apply Tendsto.congr' hchange.symm
  have hi : ∫ _ : KatoPlane, f a ∂normalPair = f a := by simp
  rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun t => (hf.comp (by
      unfold displace
      fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun p => hM _
  · exact integrable_const M
  · apply ae_of_all
    intro p
    have hc : Continuous (fun t => f (displace ωx ωy t a p)) :=
      hf.comp (by unfold displace drift scale; fun_prop)
    have hlim := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hzero : displace ωx ωy 0 a p = a := by
      ext <;> simp [displace, drift, scale]
    rw [hzero] at hlim
    exact hlim

private theorem axis_detailedBalance {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (a b : ℝ) :
    axis ω t a b * Real.exp (-(ω * a ^ 2) / 2) =
      axis ω t b a * Real.exp (-(ω * b ^ 2) / 2) := by
  have hs : scale ω t ≠ 0 := (scale_pos hω ht).ne'
  have he : drift ω t ^ 2 = Real.exp (-(2 * ω) * t) := by
    unfold drift
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hscale : 2 * ω * scale ω t = 1 - drift ω t ^ 2 := by
    rw [he, scale]
    field_simp [hω.ne']
  have hid : -((drift ω t * a - b) ^ 2) - (2 * ω * scale ω t) * a ^ 2 =
      -((drift ω t * b - a) ^ 2) - (2 * ω * scale ω t) * b ^ 2 := by
    rw [hscale]
    ring
  have harg : -((drift ω t * a - b) ^ 2) / (4 * scale ω t) - ω * a ^ 2 / 2 =
      -((drift ω t * b - a) ^ 2) / (4 * scale ω t) - ω * b ^ 2 / 2 := by
    apply (mul_right_cancel₀ (show 4 * scale ω t ≠ 0 by positivity [scale_pos hω ht]))
    convert hid using 1 <;> field_simp [hs] <;> ring
  unfold axis density
  simp only [div_div, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  simpa only [sub_eq_add_neg, neg_div] using harg

/-- Detailed balance of the exact anisotropic Mehler density with the invariant Gaussian. -/
theorem kernel_detailedBalance {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (a b : KatoPlane) :
    kernel ωx ωy t a.1 a.2 b.1 b.2 * invariantWeight ωx ωy a =
      kernel ωx ωy t b.1 b.2 a.1 a.2 * invariantWeight ωx ωy b := by
  unfold kernel invariantWeight
  rw [show -(ωx * a.1 ^ 2 + ωy * a.2 ^ 2) / 2 =
    -(ωx * a.1 ^ 2) / 2 + -(ωy * a.2 ^ 2) / 2 by ring,
    show -(ωx * b.1 ^ 2 + ωy * b.2 ^ 2) / 2 =
      -(ωx * b.1 ^ 2) / 2 + -(ωy * b.2 ^ 2) / 2 by ring,
    Real.exp_add, Real.exp_add]
  calc
    _ = (axis ωx t a.1 b.1 * Real.exp (-(ωx * a.1 ^ 2) / 2)) *
        (axis ωy t a.2 b.2 * Real.exp (-(ωy * a.2 ^ 2) / 2)) := by ring
    _ = (axis ωx t b.1 a.1 * Real.exp (-(ωx * b.1 ^ 2) / 2)) *
        (axis ωy t b.2 a.2 * Real.exp (-(ωy * b.2 ^ 2) / 2)) := by
      rw [axis_detailedBalance hx ht, axis_detailedBalance hy ht]
    _ = _ := by ring

/-- Global Kato control gives integrability of the actual rough interaction against the
invariant Gaussian. No Gaussian-L² assumption on the interaction is needed. -/
theorem integrable_invariantWeight_mul_of_kato {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Integrable (fun b => invariantWeight ωx ωy b * w b) := by
  let S : ℝ := 1 / (2 * min ωx ωy)
  have hm : 0 < min ωx ωy := lt_min hx hy
  have hS : 0 < S := by dsimp [S]; positivity
  let C : ℝ := 4 * Real.pi * S
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  refine ⟨((show Measurable (invariantWeight ωx ωy) by unfold invariantWeight; fun_prop).mul
    hw).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hHeatMeas : Measurable (fun b => relativeHeat S ((0 : KatoPlane) - b) *
      ENNReal.ofReal |w b|) := by unfold relativeHeat; fun_prop
  calc
    _ ≤ ∫⁻ b, ENNReal.ofReal C *
        (relativeHeat S ((0 : KatoPlane) - b) * ENNReal.ofReal |w b|) := by
      apply lintegral_mono
      intro b
      change ENNReal.ofReal ‖invariantWeight ωx ωy b * w b‖ ≤
        ENNReal.ofReal C * (relativeHeat S (0 - b) * ENNReal.ofReal |w b|)
      have hpos : 0 < invariantWeight ωx ωy b := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos,
        ENNReal.ofReal_mul hpos.le, ← mul_assoc]
      apply mul_le_mul_left
      unfold relativeHeat
      rw [← ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      change invariantWeight ωx ωy b ≤ C * (C⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      apply Real.exp_le_exp.mpr
      simp only [zero_sub, Prod.fst_neg, Prod.snd_neg, neg_sq]
      have hscale : 1 / (4 * S) = min ωx ωy / 2 := by
        dsimp [S]
        field_simp [hm.ne']
        ring
      rw [show -(b.1 ^ 2 + b.2 ^ 2) / (4 * S) =
        -(b.1 ^ 2 + b.2 ^ 2) * (1 / (4 * S)) by ring, hscale]
      have h1 := mul_le_mul_of_nonneg_right (min_le_left ωx ωy) (sq_nonneg b.1)
      have h2 := mul_le_mul_of_nonneg_right (min_le_right ωx ωy) (sq_nonneg b.2)
      linarith
    _ = ENNReal.ofReal C * pairHeatAverage w S 0 := lintegral_const_mul _ hHeatMeas
    _ ≤ ENNReal.ofReal C * B := mul_le_mul_right (hHeat S le_rfl 0) _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB

private theorem kernel_integrable {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : KatoPlane) :
    Integrable (fun b : KatoPlane => kernel ωx ωy t a.1 a.2 b.1 b.2) := by
  simp only [kernel, axis_eq_gaussianPDFReal hx ht, axis_eq_gaussianPDFReal hy ht]
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

private theorem kernel_integral_eq_one {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : KatoPlane) :
    (∫ b : KatoPlane, kernel ωx ωy t a.1 a.2 b.1 b.2) = 1 := by
  simpa [applyKernel] using
    (applyKernel_eq_expectation hx hy ht
      (f := fun _ : KatoPlane => (1 : ℝ)) measurable_const a)

private theorem applyKernel_measurable (ωx ωy t : ℝ)
    {f : KatoPlane → ℝ} (hf : Measurable f) :
    Measurable (fun a : KatoPlane => applyKernel ωx ωy f t a.1 a.2) := by
  have hm : Measurable (fun p : KatoPlane × KatoPlane =>
      kernel ωx ωy t p.1.1 p.1.2 p.2.1 p.2.2 * f p.2) := by
    unfold kernel axis density
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private def pairedKernel (ωx ωy t : ℝ) (c ψ : KatoPlane → ℝ)
    (p : KatoPlane × KatoPlane) : ℝ :=
  (kernel ωx ωy t p.1.1 p.1.2 p.2.1 p.2.2 * ψ p.2) * c p.1

private theorem kernel_lintegral_eq_one {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (a : KatoPlane) :
    (∫⁻ b : KatoPlane, ENNReal.ofReal (kernel ωx ωy t a.1 a.2 b.1 b.2)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable hx hy ht a)
    (ae_of_all _ (kernel_nonneg ωx ωy t a)), kernel_integral_eq_one hx hy ht,
    ENNReal.ofReal_one]

private theorem pairedKernel_lintegral_bound {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {c ψ : KatoPlane → ℝ} {M : ℝ} (hM : ∀ a, ‖ψ a‖ ≤ M) (b : KatoPlane) :
    (∫⁻ a : KatoPlane, ENNReal.ofReal ‖pairedKernel ωx ωy t c ψ (b, a)‖) ≤
      ENNReal.ofReal M * ENNReal.ofReal ‖c b‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hk : Measurable (fun a : KatoPlane =>
      ENNReal.ofReal (kernel ωx ωy t b.1 b.2 a.1 a.2)) := by
    unfold kernel axis density
    fun_prop
  calc
    _ ≤ ∫⁻ a : KatoPlane, (ENNReal.ofReal M * ENNReal.ofReal ‖c b‖) *
        ENNReal.ofReal (kernel ωx ωy t b.1 b.2 a.1 a.2) := by
      apply lintegral_mono
      intro a
      change ENNReal.ofReal ‖(kernel ωx ωy t b.1 b.2 a.1 a.2 * ψ a) * c b‖ ≤
        (ENNReal.ofReal M * ENNReal.ofReal ‖c b‖) *
          ENNReal.ofReal (kernel ωx ωy t b.1 b.2 a.1 a.2)
      have h := kernel_nonneg ωx ωy t b a
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h,
        ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (mul_nonneg hM0 (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (kernel ωx ωy t b.1 b.2 a.1 a.2 * M) * ‖c b‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM a) h) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [lintegral_const_mul _ hk, kernel_lintegral_eq_one hx hy ht, mul_one]

private theorem pairedKernel_integrable {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {c ψ : KatoPlane → ℝ} (hc : Measurable c) (hψ : Measurable ψ)
    {M : ℝ} (hM : ∀ a, ‖ψ a‖ ≤ M) (hci : Integrable c) :
    Integrable (pairedKernel ωx ωy t c ψ) := by
  let q := pairedKernel ωx ωy t c ψ
  have hq : Measurable q := by
    unfold q pairedKernel kernel axis density
    fun_prop
  refine ⟨hq.aestronglyMeasurable, (hasFiniteIntegral_iff_norm q).2 ?_⟩
  rw [Measure.volume_eq_prod, lintegral_prod _ (hq.norm.ennreal_ofReal.aemeasurable)]
  calc
    _ ≤ ∫⁻ b : KatoPlane, ENNReal.ofReal M * ENNReal.ofReal ‖c b‖ :=
      lintegral_mono (pairedKernel_lintegral_bound hx hy ht hM)
    _ = ENNReal.ofReal M * ∫⁻ b : KatoPlane, ENNReal.ofReal ‖c b‖ :=
      lintegral_const_mul _ hc.norm.ennreal_ofReal
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hasFiniteIntegral_iff_norm c).1 hci.2)

/-- Detailed balance moves the kernel from rough endpoint data onto a bounded test.
The integrability premise follows from global Kato control. -/
theorem applyKernel_pairing_swap {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    {w ψ : KatoPlane → ℝ} (hw : Measurable w) (hψ : Measurable ψ)
    {M : ℝ} (hM : ∀ a, ‖ψ a‖ ≤ M)
    (hwi : Integrable (fun b => invariantWeight ωx ωy b * w b)) :
    (∫ a, applyKernel ωx ωy w t a.1 a.2 * (invariantWeight ωx ωy a * ψ a)) =
      ∫ b, applyKernel ωx ωy ψ t b.1 b.2 * (invariantWeight ωx ωy b * w b) := by
  let c : KatoPlane → ℝ := fun b => invariantWeight ωx ωy b * w b
  let q := pairedKernel ωx ωy t c ψ
  have hc : Measurable c := by unfold c invariantWeight; fun_prop
  have hjoint : Integrable q := pairedKernel_integrable hx hy ht hc hψ hM hwi
  calc
    _ = ∫ a, ∫ b, q (b, a) := by
      apply integral_congr_ae
      apply ae_of_all
      intro a
      change (∫ b : KatoPlane, kernel ωx ωy t a.1 a.2 b.1 b.2 * w b) *
        (invariantWeight ωx ωy a * ψ a) = _
      rw [← integral_mul_const]
      apply integral_congr_ae
      apply ae_of_all
      intro b
      dsimp [q, pairedKernel, c]
      rw [show kernel ωx ωy t a.1 a.2 b.1 b.2 * w b * (invariantWeight ωx ωy a * ψ a) =
        (kernel ωx ωy t a.1 a.2 b.1 b.2 * invariantWeight ωx ωy a) * (w b * ψ a) by ring,
        kernel_detailedBalance hx hy ht]
      ring
    _ = ∫ b, ∫ a, q (b, a) := by
      apply (integral_integral_swap (f := fun b a => q (b, a)) ?_).symm
      rwa [← Measure.volume_eq_prod]
    _ = _ := by simp only [q, pairedKernel, applyKernel, integral_mul_const, c]

/-- The exact weak short-time limit for measurable global-Kato inputs. A compact
continuous Lebesgue test is represented by `ψ = φ / invariantWeight`. -/
theorem tendsto_applyKernel_pairing_of_kato {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w ψ : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ a, ‖ψ a‖ ≤ M) :
    Tendsto (fun t => ∫ a, applyKernel ωx ωy w t a.1 a.2 *
      (invariantWeight ωx ωy a * ψ a)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, w a * (invariantWeight ωx ωy a * ψ a))) := by
  have hwi := integrable_invariantWeight_mul_of_kato hx hy hw hKato
  let c : KatoPlane → ℝ := fun a => invariantWeight ωx ωy a * w a
  have hc : Measurable c := by unfold c invariantWeight; fun_prop
  have heq : (fun t => ∫ a, applyKernel ωx ωy w t a.1 a.2 *
      (invariantWeight ωx ωy a * ψ a)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => ∫ a, applyKernel ωx ωy ψ t a.1 a.2 * c a := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact applyKernel_pairing_swap hx hy ht hw hψ.measurable hM hwi
  apply Tendsto.congr' heq.symm
  have hlimit : (∫ a, w a * (invariantWeight ωx ωy a * ψ a)) = ∫ a, ψ a * c a := by
    apply integral_congr_ae
    exact ae_of_all _ (fun a => by unfold c; ring)
  rw [hlimit]
  apply tendsto_integral_filter_of_dominated_convergence (fun a => M * ‖c a‖)
  · exact Eventually.of_forall fun t =>
      ((applyKernel_measurable ωx ωy t hψ.measurable).mul hc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    apply ae_of_all
    intro a
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_applyKernel_le hx hy ht hψ.measurable hM a)
      (norm_nonneg _)
  · exact hwi.norm.const_mul M
  · exact ae_of_all _ fun a =>
      (tendsto_applyKernel_of_bounded_continuous hx hy hψ hM a).mul_const (c a)

/-- Initial pairing limit for every compact continuous Lebesgue test. -/
theorem tendsto_applyKernel_compact_test_of_kato {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w φ : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ a, applyKernel ωx ωy w t a.1 a.2 * φ a) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, w a * φ a)) := by
  let ψ : KatoPlane → ℝ := fun a => φ a / invariantWeight ωx ωy a
  have hpos (a : KatoPlane) : 0 < invariantWeight ωx ωy a := Real.exp_pos _
  have hψ : Continuous ψ :=
    hφ.div (by unfold invariantWeight; fun_prop) (fun a => (hpos a).ne')
  have hψc : HasCompactSupport ψ := by
    have hprod : ψ = φ * fun a => (invariantWeight ωx ωy a)⁻¹ := by
      funext a
      exact div_eq_mul_inv _ _
    rw [hprod]
    exact hφc.mul_right
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have heq (a : KatoPlane) : invariantWeight ωx ωy a * ψ a = φ a := by
    dsimp [ψ]
    rw [mul_comm, div_mul_cancel₀ _ (hpos a).ne']
  simpa only [heq] using tendsto_applyKernel_pairing_of_kato hx hy hw hKato hψ hM

end
end C187.PassB.Mehler
