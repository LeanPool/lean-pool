/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelDampedProduct
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmTimeSeparation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # DV airy kernel projection -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter Module Topology Bornology
open ProbabilityTheory
open scoped NNReal
noncomputable section

/-- The normalized Gaussian in the occupied-coordinate approximation is the
real Gaussian density with variance `2*d`, by `ProbabilityTheory.gaussianPDFReal_def`.
This identifies the density in the Gaussian calculation for the Lean derivation
of the kernel in Dauvergne–Virág arXiv:1812.00311v4, Equation (3), supporting
the count variance bound cited in §5. -/
theorem physical_airy_gaussian_density_eq {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    (1 / (2 * Real.sqrt d)) *
      (Real.exp (-((1 / (2 * Real.sqrt d)) * (u - v)) ^ 2) / Real.sqrt Real.pi) =
      gaussianPDFReal u (2 * d).toNNReal v := by
  have hv : (((2 * d).toNNReal : ℝ≥0) : ℝ) = 2 * d := by
    rw [Real.coe_toNNReal]
    positivity
  have hs : Real.sqrt (2 * Real.pi * (((2 * d).toNNReal : ℝ≥0) : ℝ)) =
      2 * Real.sqrt d * Real.sqrt Real.pi := by
    rw [hv]
    have hrad : 2 * Real.pi * (2 * d) = (4 * d) * Real.pi := by ring
    rw [hrad, Real.sqrt_mul (by positivity : 0 ≤ 4 * d)]
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
    rw [show Real.sqrt 4 = 2 by norm_num]
  have he : ((1 / (2 * Real.sqrt d)) * (u - v)) ^ 2 =
      (u - v) ^ 2 / (2 * (((2 * d).toNNReal : ℝ≥0) : ℝ)) := by
    rw [hv]
    field_simp [hd.ne']
    rw [Real.sq_sqrt hd.le]
    ring
  rw [gaussianPDFReal_def]
  change _ = (Real.sqrt (2 * Real.pi * (((2 * d).toNNReal : ℝ≥0) : ℝ)))⁻¹ *
      Real.exp (-(v-u)^2 / (2 * (((2 * d).toNNReal : ℝ≥0) : ℝ)))
  have hrev : (u - v) ^ 2 = (v - u) ^ 2 := by ring
  rw [hs, ← hrev, he]
  field_simp [Real.sqrt_pos.2 hd, Real.sqrt_pos.2 Real.pi_pos]

/-- The exact variance-`2*d` density is integrable and has full-line mass one,
by `ProbabilityTheory.integrable_gaussianPDFReal` and
`ProbabilityTheory.integral_gaussianPDFReal_eq_one`; this is the normalization
input for the Gaussian calculation in the Lean derivation of the kernel in
Dauvergne–Virág arXiv:1812.00311v4, Equation (3), supporting the count variance
bound cited in §5. -/
theorem physical_airy_gaussian_density_mass {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Integrable (fun v : ℝ => gaussianPDFReal u (2 * d).toNNReal v) ∧
      (∫ v : ℝ, gaussianPDFReal u (2 * d).toNNReal v) = 1 := by
  have hvar : (2 * d).toNNReal ≠ 0 := by positivity
  exact ⟨integrable_gaussianPDFReal u _, integral_gaussianPDFReal_eq_one u hvar⟩

/-- The occupied profile is integrable, by the exponential envelope
`physicalAiryProfile_exp_bound`. This is a preliminary analytic step for the
kernel calculation underlying the count moments in DV §5. -/
theorem physical_airy_occupied_profile_integrable (x : ℝ) :
    IntegrableOn (fun u : ℝ => physicalAiryProfile (x + u)) (Ioi 0) := by
  obtain ⟨C, _, hbound⟩ := physicalAiryProfile_exp_bound.2.2
  have hm : Measurable (fun u : ℝ => physicalAiryProfile (x + u)) :=
    continuous_airyContour.2.measurable.comp (by fun_prop)
  apply ((integrableOn_exp_mul_Ioi (show -(1 : ℝ) < 0 by norm_num) 0).const_mul
    (C * Real.exp (-x))).mono' hm.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs]
  calc
    _ ≤ C * Real.exp (-(x + u)) := hbound (x + u)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The occupied profile is integrable on the full line after extension by zero.
This is the full-line form of `physical_airy_occupied_profile_integrable`, used
in the Gaussian approximation for the DV §5 count moments. -/
theorem physical_airy_occupied_indicator_integrable (x : ℝ) :
    Integrable ((Ioi (0 : ℝ)).indicator (fun u => physicalAiryProfile (x + u))) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact physical_airy_occupied_profile_integrable x

/-- The exponential envelope `physicalAiryProfile_exp_bound` bounds each
occupied profile uniformly, as needed for the Gaussian limit underlying DV §5. -/
theorem physical_airy_occupied_indicator_bound (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      |(Ioi (0 : ℝ)).indicator (fun v => physicalAiryProfile (x + v)) u| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := physicalAiryProfile_exp_bound.2.2
  refine ⟨C * Real.exp (-x), mul_nonneg hC (Real.exp_nonneg _), fun u => ?_⟩
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
    calc
      _ ≤ C * Real.exp (-(x + u)) := hbound (x + u)
      _ ≤ C * Real.exp (-x) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        linarith
  · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu), abs_zero]
    exact mul_nonneg hC (Real.exp_nonneg _)

/-- By `continuous_airyContour`, the zero extension of the occupied profile is continuous at
positive
spectral parameters. This is the pointwise condition used in the Gaussian
approximation associated with the DV §5 count moments. -/
theorem physical_airy_occupied_indicator_continuousAt (x : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt ((Ioi (0 : ℝ)).indicator (fun v => physicalAiryProfile (x + v))) u := by
  have hc : ContinuousAt (fun v : ℝ => physicalAiryProfile (x + v)) u :=
    (continuous_airyContour.2.comp (by fun_prop)).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact indicator_of_mem hv (fun v : ℝ => physicalAiryProfile (x + v))

/-- The normalized Gaussian is an approximate identity at every positive
occupied coordinate of the zero-extended Airy profile, by
`tendsto_integral_comp_smul_smul_of_integrable'`. This is the local
Gaussian projection step in the Lean derivation of the kernel in
Dauvergne–Virág arXiv:1812.00311v4, Equation (3), supporting the count variance
bound cited in §5. -/
theorem physical_airy_occupied_gaussian_approx (x : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun d : ℝ => ∫ v : ℝ,
      ((1 / (2 * Real.sqrt d)) *
        ((Real.exp (-((1 / (2 * Real.sqrt d)) * (u - v)) ^ 2)) / Real.sqrt Real.pi)) *
          (Ioi (0 : ℝ)).indicator (fun w => physicalAiryProfile (x + w)) v)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 ((Ioi (0 : ℝ)).indicator (fun w => physicalAiryProfile (x + w)) u)) := by
  let φ : ℝ → ℝ := fun v => Real.exp (-v ^ 2) / Real.sqrt Real.pi
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun w => physicalAiryProfile (x + w))
  have hφ_nonneg : ∀ v, 0 ≤ φ v := by
    intro v
    dsimp [φ]
    positivity
  have hφ_int : ∫ v : ℝ, φ v = 1 := by
    calc
      ∫ v : ℝ, φ v = (Real.sqrt Real.pi)⁻¹ *
          ∫ v : ℝ, Real.exp (-(1 : ℝ) * v ^ 2) := by
        have hf : (fun v : ℝ => Real.exp (-v ^ 2) / Real.sqrt Real.pi) =
            fun v => (Real.sqrt Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * v ^ 2) := by
          funext v
          rw [show -(1 : ℝ) * v ^ 2 = -v ^ 2 by ring, div_eq_mul_inv]
          ring
        rw [hf, integral_const_mul]
      _ = 1 := by
        rw [integral_gaussian (1 : ℝ)]
        rw [show Real.pi / 1 = Real.pi by ring]
        field_simp
  have hφ_tail : Tendsto (fun v : ℝ => ‖v‖ ^ (finrank ℝ ℝ) * φ v)
      (cobounded ℝ) (𝓝 0) := by
    have ht := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (by norm_num : (0 : ℝ) < 1) (1 : ℝ)
    have hdim : finrank ℝ ℝ = 1 := finrank_self ℝ
    have hnorm : ∀ v : ℝ, ‖v‖ = |v| := fun v => Real.norm_eq_abs v
    have heq : (fun v : ℝ => ‖v‖ ^ (finrank ℝ ℝ) * φ v) =
        fun v => (Real.sqrt Real.pi)⁻¹ * (|v| ^ (1 : ℝ) * Real.exp (-v ^ 2)) := by
      funext v
      rw [hdim, hnorm v]
      dsimp [φ]
      rw [div_eq_mul_inv, Real.rpow_one]
      ring
    rw [heq]
    simpa [Metric.cobounded_eq_cocompact, zero_mul] using
      (ht.const_mul (Real.sqrt Real.pi)⁻¹)
  have hpeak := tendsto_integral_comp_smul_smul_of_integrable'
      hφ_nonneg hφ_int hφ_tail
      (physical_airy_occupied_indicator_integrable x)
      (physical_airy_occupied_indicator_continuousAt x hu)
  have hc : Tendsto (fun d : ℝ => 1 / (2 * Real.sqrt d)) (nhdsWithin (0 : ℝ) (Ioi 0)) atTop := by
    have hs : Tendsto (fun d : ℝ => Real.sqrt d)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) := by
      have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto
      simpa using hcont.mono_left nhdsWithin_le_nhds
    have hs' : Tendsto (fun d : ℝ => 2 * Real.sqrt d)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin (0 : ℝ) (Ioi 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (tendsto_const_nhds.mul hs)
      · filter_upwards [self_mem_nhdsWithin] with d hd
        exact mul_pos (by norm_num) (Real.sqrt_pos.2 hd)
    have hi := (tendsto_inv_nhdsGT_zero).comp hs'
    convert hi using 1
    ext d
    simp [one_div]
  have hcomp := hpeak.comp hc
  refine hcomp.congr' ?_
  filter_upwards with d
  simp only [Function.comp_apply, smul_eq_mul, Module.finrank_self]
  norm_num [φ, g, Module.finrank_self]


/-- The occupied exponential envelope makes the loss from the damping factor
uniformly linear in its parameter. This estimate supports the Gaussian
calculation in the Lean derivation of the kernel in Dauvergne–Virág
arXiv:1812.00311v4, Equation (3), and thus the count variance bound cited in
§5. It uses `physicalAiryProfile_exp_bound`. -/
theorem physical_airy_occupied_damping_error_bound (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d u : ℝ, 0 ≤ d → 0 ≤ u →
      |physicalAiryProfile (x + u) * (Real.exp (-d * u / 2) - 1)| ≤ C * d := by
  obtain ⟨B, hB, hbound⟩ := physicalAiryProfile_exp_bound.2.2
  refine ⟨B * Real.exp (-x) * Real.exp (-1) / 2, by positivity, ?_⟩
  intro d u hd hu
  have ht : -d * u / 2 ≤ 0 := by nlinarith [mul_nonneg hd hu]
  have he : Real.exp (-d * u / 2) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
  have hl := Real.add_one_le_exp (-d * u / 2)
  have herr : |Real.exp (-d * u / 2) - 1| ≤ d * u / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith
  have hp : |physicalAiryProfile (x + u)| ≤ B * Real.exp (-x) * Real.exp (-u) := by
    calc
      _ ≤ B * Real.exp (-(x + u)) := hbound (x + u)
      _ = _ := by rw [show -(x + u) = -x + -u by ring, Real.exp_add]; ring
  have hexp := Real.mul_exp_neg_le_exp_neg_one u
  rw [abs_mul]
  calc
    _ ≤ (B * Real.exp (-x) * Real.exp (-u)) * (d * u / 2) :=
      mul_le_mul hp herr (abs_nonneg _) (by positivity)
    _ = (B * Real.exp (-x) * d / 2) * (u * Real.exp (-u)) := by ring
    _ ≤ (B * Real.exp (-x) * d / 2) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

private theorem density_integral_sub_bound
    {ρ f g : ℝ → ℝ} {B ε : ℝ}
    (hρ : Integrable ρ) (hn : ∀ v, 0 ≤ ρ v) (hmass : (∫ v, ρ v) = 1)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hfb : ∀ v, ‖f v‖ ≤ B) (hgb : ∀ v, ‖g v‖ ≤ B)
    (herr : ∀ v, ‖f v - g v‖ ≤ ε) :
    ‖(∫ v, ρ v * f v) - (∫ v, ρ v * g v)‖ ≤ ε := by
  have hfi : Integrable (fun v => ρ v * f v) := hρ.mul_bdd hf (ae_of_all _ hfb)
  have hgi : Integrable (fun v => ρ v * g v) := hρ.mul_bdd hg (ae_of_all _ hgb)
  have hεi : Integrable (fun v => ε * ρ v) := hρ.const_mul ε
  rw [← integral_sub hfi hgi]
  calc
    _ ≤ ∫ v, ε * ρ v := by
      apply norm_integral_le_of_norm_le hεi
      apply ae_of_all _
      intro v
      rw [← mul_sub, norm_mul, Real.norm_eq_abs (ρ v), abs_of_nonneg (hn v), mul_comm ε]
      exact mul_le_mul_of_nonneg_left (herr v) (hn v)
    _ = ε := by rw [integral_const_mul, hmass, mul_one]

-- Both profiles are extended by zero, so their difference vanishes on the unoccupied region.
private theorem occupied_density_estimates (x : ℝ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (u d : ℝ), 0 < d →
      let f := (Ioi (0 : ℝ)).indicator (fun v => physicalAiryProfile (x + v))
      let g := (Ioi (0 : ℝ)).indicator
        (fun v => physicalAiryProfile (x + v) * Real.exp (-d * v / 2))
      let ρ := gaussianPDFReal u (2 * d).toNNReal
      ‖(∫ v, ρ v * g v) - (∫ v, ρ v * f v)‖ ≤ C * d ∧
      ‖∫ v, ρ v * g v‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := physical_airy_occupied_indicator_bound x
  obtain ⟨C, hC, herror⟩ := physical_airy_occupied_damping_error_bound x
  refine ⟨B, C, hB, hC, fun u d hd => ?_⟩
  dsimp only
  let f := (Ioi (0 : ℝ)).indicator (fun v => physicalAiryProfile (x + v))
  let g := (Ioi (0 : ℝ)).indicator
    (fun v => physicalAiryProfile (x + v) * Real.exp (-d * v / 2))
  let ρ := gaussianPDFReal u (2 * d).toNNReal
  change ‖(∫ v, ρ v * g v) - (∫ v, ρ v * f v)‖ ≤ C * d ∧
    ‖∫ v, ρ v * g v‖ ≤ B
  have hf : AEStronglyMeasurable f volume :=
    (physical_airy_occupied_indicator_integrable x).aestronglyMeasurable
  have hg : AEStronglyMeasurable g volume :=
    ((integrable_indicator_iff measurableSet_Ioi).2
      (physical_airy_damped_profile_integrable x hd)).aestronglyMeasurable
  have hfb (v : ℝ) : ‖f v‖ ≤ B := hbound v
  have hgb (v : ℝ) : ‖g v‖ ≤ B := by
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · have hv' : 0 < v := hv
      have he : Real.exp (-d * v / 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hd hv'])
      have hb := hbound v
      rw [indicator_of_mem hv] at hb
      rw [Real.norm_eq_abs, show g v = _ from indicator_of_mem hv _, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans (by rwa [mul_one])
    · rw [show g v = 0 from indicator_of_notMem hv _, norm_zero]
      exact hB
  have herr (v : ℝ) : ‖g v - f v‖ ≤ C * d := by
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · have hv' : 0 < v := hv
      rw [Real.norm_eq_abs, show g v = _ from indicator_of_mem hv _,
        show f v = _ from indicator_of_mem hv _, ← mul_sub_one]
      exact herror d v hd.le hv'.le
    · rw [show g v = 0 from indicator_of_notMem hv _,
        show f v = 0 from indicator_of_notMem hv _, sub_zero, norm_zero]
      exact mul_nonneg hC hd.le
  obtain ⟨hρ, hm⟩ := physical_airy_gaussian_density_mass hd u
  have hn : ∀ v, 0 ≤ ρ v := gaussianPDFReal_nonneg _ _
  have hdiff := density_integral_sub_bound hρ hn hm hg hf hgb hfb herr
  have hz : AEStronglyMeasurable (fun _ : ℝ => (0 : ℝ)) volume :=
    aestronglyMeasurable_const
  have hb := density_integral_sub_bound hρ hn hm hg hz hgb
    (fun _ => by simpa using hB) (fun v => by simpa using hgb v)
  exact ⟨hdiff, by simpa only [mul_zero, integral_zero, sub_zero] using hb⟩


private theorem gaussian_density_eq_damped_factor {d : ℝ} (hd : 0 < d) (u v : ℝ) :
    gaussianPDFReal u (2 * d).toNNReal v =
      Real.sqrt (Real.pi / d) / (2 * Real.pi) * Real.exp (-(u - v)^2 / (4 * d)) := by
  rw [← physical_airy_gaussian_density_eq hd]
  have hsq : ((1 / (2 * Real.sqrt d)) * (u - v)) ^ 2 = (u - v)^2 / (4 * d) := by
    field_simp [hd.ne', Real.sqrt_ne_zero'.2 hd]
    rw [Real.sq_sqrt hd.le]
    ring
  rw [hsq, neg_div, Real.sqrt_div Real.pi_pos.le]
  have hp := Real.sq_sqrt Real.pi_pos.le
  ring_nf
  field_simp [Real.sqrt_ne_zero'.2 hd, Real.sqrt_ne_zero'.2 Real.pi_pos]
  nlinarith only [hp]

private theorem occupied_damped_integral_tendsto (x y : ℝ) :
    Tendsto (fun d : ℝ => ∫ z : ℝ, Real.exp (d*z) *
      physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y)
      (𝓝[>] (0 : ℝ)) (𝓝 (physicalAirySpectralKernel 0 x y)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let A (x u : ℝ) := physicalAiryProfile (x + u)
  let D (d x u : ℝ) := A x u * Real.exp (-d * u / 2)
  let f := (Ioi (0 : ℝ)).indicator (A y)
  let g (d : ℝ) := (Ioi (0 : ℝ)).indicator (D d y)
  let ρ (d u : ℝ) := gaussianPDFReal u (2 * d).toNNReal
  let H (d u : ℝ) := ∫ v, ρ d u v * g d v
  let J (d u : ℝ) := ∫ v, ρ d u v * f v
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  have hzero : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    nhdsWithin_le_nhds
  obtain ⟨B, C, _, _, hest⟩ := occupied_density_estimates y
  -- The uniform damping error tends to zero, leaving the undamped approximate identity.
  have hlocal (u : ℝ) (hu : 0 < u) : Tendsto (fun d => H d u)
      (𝓝[>] (0 : ℝ)) (𝓝 (A y u)) := by
    have hJ : Tendsto (fun d => J d u) (𝓝[>] (0 : ℝ)) (𝓝 (A y u)) := by
      have ht := physical_airy_occupied_gaussian_approx y hu
      rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)] at ht
      apply ht.congr'
      filter_upwards [hpos] with d hd
      simp only [J, ρ, f, A, physical_airy_gaussian_density_eq hd]
    have herror : Tendsto (fun d => H d u - J d u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simp only [sub_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      · filter_upwards [hpos] with d hd
        exact (hest u d hd).1
      · simpa only [mul_zero] using hzero.const_mul C
    simpa only [sub_add_cancel, zero_add] using herror.add hJ
  -- Rewrite the actual damped convolution using the full-line density integral.
  let G (d : ℝ) (p : ℝ × ℝ) :=
    A x p.1 * Real.exp (-d*p.1/2) *
      (Real.sqrt (Real.pi/d) / (2*Real.pi) * Real.exp (-(p.1-p.2)^2/(4*d))) *
      A y p.2 * Real.exp (-d*p.2/2)
  have hrow {d : ℝ} (hd : 0 < d) (u : ℝ) :
      (∫ v, G d (u,v) ∂μ) = D d x u * H d u := by
    change _ = D d x u * (∫ v, ρ d u v * g d v)
    have he : (fun v => ρ d u v * g d v) =
        (Ioi (0 : ℝ)).indicator (fun v => ρ d u v * D d y v) := by
      funext v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · simp only [g, indicator_of_mem hv]
      · simp only [g, indicator_of_notMem hv, mul_zero]
    rw [he, integral_indicator measurableSet_Ioi]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    dsimp [G, D, ρ]
    rw [gaussian_density_eq_damped_factor hd]
    ring
  -- The bounded Gaussian averages and the integrable outer profile justify the limit.
  have hlim : Tendsto (fun d => ∫ u, D d x u * H d u ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u, A x u * A y u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => B * |A x u|)
    · filter_upwards [hpos] with d hd
      have hi : Integrable (fun u => ∫ v, G d (u,v) ∂μ) μ :=
        (physical_airy_kernel_damped_comp hd x y).2.2.2.2.1
      simpa only [hrow hd] using hi.aestronglyMeasurable
    · filter_upwards [hpos] with d hd
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      have he : Real.exp (-d * u / 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hd hu'])
      rw [norm_mul, show ‖D d x u‖ = |A x u| * Real.exp (-d * u / 2) by
        rw [Real.norm_eq_abs, show D d x u = _ from rfl, abs_mul,
          abs_of_pos (Real.exp_pos _)]]
      calc
        _ ≤ |A x u| * ‖H d u‖ := by
          gcongr
          simpa only [mul_one] using mul_le_mul_of_nonneg_left he (abs_nonneg (A x u))
        _ ≤ |A x u| * B :=
          mul_le_mul_of_nonneg_left (hest u d hd).2 (abs_nonneg _)
        _ = _ := mul_comm _ _
    · exact (physical_airy_occupied_profile_integrable x).abs.const_mul B
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hD : Tendsto (fun d => D d x u) (𝓝[>] (0 : ℝ)) (𝓝 (A x u)) := by
        have hc : Continuous (fun d : ℝ => D d x u) := by dsimp [D]; fun_prop
        simpa [D] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hD.mul (hlocal u hu)
  have hexp : Tendsto (fun d : ℝ => Real.exp (d^3/12)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun d : ℝ => Real.exp (d^3/12)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hexp.mul hlim
  simp only [one_mul] at hprod
  have hk : physicalAirySpectralKernel 0 x y = ∫ u, A x u * A y u ∂μ := by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ↓reduceIte, zero_mul,
      Real.exp_zero, one_mul, A, μ]
  rw [hk]
  apply hprod.congr'
  filter_upwards [hpos] with d hd
  have he := (physical_airy_kernel_damped_comp hd x y).2.2.2.2.2
  change _ = Real.exp (d^3/12) * ∫ u, ∫ v, G d (u,v) ∂μ ∂μ at he
  rw [he]
  simp only [hrow hd]


private theorem kernel_zero_symm (x z : ℝ) :
    physicalAirySpectralKernel 0 x z = physicalAirySpectralKernel 0 z x := by
  simp only [physicalAirySpectralKernel, lt_self_iff_false, ↓reduceIte, zero_mul,
    Real.exp_zero, one_mul]
  apply integral_congr_ae
  filter_upwards with u
  exact mul_comm _ _

-- Once the undamped integrand is integrable, the unit-parameter weighted
-- integrand supplies the positive-tail majorant for passage to the limit.
private theorem integral_damping_tendsto {F : ℝ → ℝ} (hF : Integrable F)
    (h1 : Integrable (fun z => Real.exp z * F z)) :
    Tendsto (fun d : ℝ => ∫ z, Real.exp (d * z) * F z)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, F z)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => |F z| + |Real.exp z * F z|)
  · exact Eventually.of_forall fun d =>
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hF.aestronglyMeasurable
  · have hsmall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hsmall] with d hd hd1
    have hd' : 0 < d := hd
    apply ae_of_all _
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hz : z ≤ 0
    · have he : Real.exp (d * z) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hd'.le hz)
      calc
        _ ≤ 1 * |F z| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_right (abs_nonneg _)
    · have he : Real.exp (d * z) ≤ Real.exp z :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        _ ≤ Real.exp z * |F z| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
        _ ≤ _ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact le_add_of_nonneg_left (abs_nonneg _)
  · exact hF.abs.add h1.abs
  · apply ae_of_all _
    intro z
    have hc : Continuous (fun d : ℝ => Real.exp (d * z) * F z) := by fun_prop
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem kernel_square_projection (x : ℝ) :
    Integrable (fun z => physicalAirySpectralKernel 0 x z ^ 2) ∧
      (∫ z, physicalAirySpectralKernel 0 x z ^ 2) = physicalAirySpectralKernel 0 x x := by
  let K := physicalAirySpectralKernel 0
  let S (z : ℝ) := K x z ^ 2
  let W (d z : ℝ) := Real.exp (d * z) * S z
  have hnn (d z : ℝ) : 0 ≤ W d z := mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hm : Measurable S :=
    (measurable_physicalAiry_entry measurable_const measurable_const measurable_id).pow_const 2
  have hi {d : ℝ} (hd : 0 < d) : Integrable (W d) := by
    simpa only [W, S, K, ← kernel_zero_symm x, pow_two, mul_assoc] using
      (physical_airy_kernel_damped_comp hd x x).1
  have ht : Tendsto (fun d => ∫ z, W d z) (𝓝[>] (0 : ℝ)) (𝓝 (K x x)) := by
    simpa only [W, S, K, ← kernel_zero_symm x, pow_two, mul_assoc] using
      occupied_damped_integral_tendsto x x
  -- On the negative half-line the sequence of weighted squares increases to the square.
  let μ := volume.restrict (Iic (0 : ℝ))
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one, one_div, Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hδwithin : Tendsto δ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ₀ (Eventually.of_forall hδ)
  have hmono (z : ℝ) (hz : z ≤ 0) : Monotone (fun n => W (δ n) z) := by
    intro n m hnm
    have hdec : δ m ≤ δ n :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.add_le_add_right hnm 1))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hdec hz)) (sq_nonneg _)
  have hL : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (W (δ n) z) ∂μ) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (S z) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        hm).ennreal_ofReal).aemeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with z hz
      intro n m hnm
      exact ENNReal.ofReal_le_ofReal (hmono z hz hnm)
    · apply ae_of_all _
      intro z
      have hc : Continuous (fun d : ℝ => W d z) := by
        dsimp [W]
        fun_prop
      simpa only [Function.comp_def, W, zero_mul, Real.exp_zero, one_mul] using
        (ENNReal.continuous_ofReal.comp hc).continuousAt.tendsto.comp hδ₀
  have hupper : (∫⁻ z, ENNReal.ofReal (S z) ∂μ) ≤ ENNReal.ofReal (K x x) := by
    apply le_of_tendsto_of_tendsto' hL (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.comp
      hδwithin))
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi (hδ n)).restrict)
      (ae_of_all _ (hnn (δ n)))]
    exact ENNReal.ofReal_le_ofReal (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (hnn (δ n))) (hi (hδ n)))
  have hneg : Integrable S μ := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    have hs (z : ℝ) : |S z| = S z := abs_of_nonneg (sq_nonneg (K x z))
    simpa only [Real.norm_eq_abs, hs] using
      hupper.trans_lt ENNReal.ofReal_lt_top
  -- On the positive half-line the weight at d = 1 dominates the undamped square.
  have hone : Integrable (fun z => Real.exp z * S z) := by
    simpa only [W, one_mul] using hi zero_lt_one
  have hpos : IntegrableOn S (Ioi (0 : ℝ)) := by
    apply hone.restrict.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K x z))]
    calc
      S z = 1 * S z := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp (le_of_lt hz)) (sq_nonneg _)
  have hS : Integrable S := by
    rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
    exact ⟨hneg, hpos⟩
  exact ⟨hS, tendsto_nhds_unique (integral_damping_tendsto hS hone) ht⟩

/-- Full-line projection for the physical equal-time Airy kernel of DV (3).
This is the projection step in the Lean derivation of the count
variance in DV §5, using `physical_airy_kernel_damped_comp`. -/
theorem physical_airy_kernel_projection (x y : ℝ) :
    Integrable (fun z => physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y) ∧
    (∫ z, physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y) =
      physicalAirySpectralKernel 0 x y := by
  -- The diagonal result places each kernel section in L². Hölder gives the cross integrability.
  have hl (a : ℝ) : MemLp (physicalAirySpectralKernel 0 a) 2 volume :=
    (memLp_two_iff_integrable_sq
      (measurable_physicalAiry_entry measurable_const measurable_const
        measurable_id).aestronglyMeasurable).2
      (kernel_square_projection a).1
  have hi : Integrable (fun z =>
      physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y) := by
    simp_rw [← kernel_zero_symm y]
    exact (hl x).integrable_mul (hl y)
  have h1 : Integrable (fun z => Real.exp z *
      (physicalAirySpectralKernel 0 x z * physicalAirySpectralKernel 0 z y)) := by
    simpa only [one_mul, mul_assoc] using (physical_airy_kernel_damped_comp zero_lt_one x y).1
  -- The two limits of the same damped cross pairing identify its undamped value.
  refine ⟨hi, tendsto_nhds_unique (integral_damping_tendsto hi h1) ?_⟩
  simpa only [mul_assoc] using occupied_damped_integral_tendsto x y

end
end PathLaws
