/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWronskian
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelGaussianComplement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWindowBounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Tactic

/-! # DV airy diagonal gaussian normalization -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- The scaled full-line square pairing at zero is the specialization of
`physical_airyContour_gaussian_complement` used in the analytic normalization
for Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_gaussian_square_pairing (d : ℝ) (hd : 0 < d) :
    Integrable (fun s : ℝ => Real.exp (d * s) * physicalAiryProfile s ^ 2) ∧
    Real.sqrt d * (∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile s ^ 2) =
      Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi) := by
  have hp := physical_airyContour_gaussian_complement hd 0 0
  change (∀ u : ℝ, Integrable (fun t : ℝ => (Complex.exp
      ((1 + (t : ℂ) * Complex.I) ^ 3 / 3 -
        (u : ℂ) * (1 + (t : ℂ) * Complex.I))).re)) ∧
    Integrable (fun s : ℝ => Real.exp (d * s) * physicalAiryProfile (0 + s) *
      physicalAiryProfile (0 + s)) ∧
    (∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile (0 + s) *
      physicalAiryProfile (0 + s)) =
      (Real.sqrt (Real.pi / d) / (2 * Real.pi)) *
        Real.exp (d ^ 3 / 12 - d * (0 + 0) / 2 - (0 - 0) ^ 2 / (4 * d)) at hp
  simp only [zero_add, sub_zero, mul_zero, zero_div, pow_two] at hp
  have hrootd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hrootpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hroot : Real.sqrt d * Real.sqrt (Real.pi / d) = Real.sqrt Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]
    field_simp [hrootd]
  refine ⟨?_, ?_⟩
  · simpa only [pow_two, mul_assoc] using hp.2.1
  · rw [show (∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile s ^ 2) =
        ∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile s * physicalAiryProfile s by
        simp only [pow_two, mul_assoc], hp.2.2]
    rw [show Real.sqrt d * (Real.sqrt (Real.pi / d) / (2 * Real.pi) *
        Real.exp (d ^ 3 / 12)) =
        (Real.sqrt d * Real.sqrt (Real.pi / d)) * Real.exp (d ^ 3 / 12) /
          (2 * Real.pi) by ring]
    rw [hroot]
    field_simp [hrootpi, ne_of_gt Real.pi_pos]
    nlinarith [hpi]


/-- The scaled full-line pairing converges to the Gaussian coefficient, by
`physical_airy_gaussian_square_pairing`. This is an analytic derivation for
Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem tendsto_physical_airy_gaussian_square_pairing :
    Tendsto (fun d : ℝ => Real.sqrt d *
      (∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile s ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have hcont : ContinuousAt (fun d : ℝ =>
      Real.exp (d ^ 3 / 12) / (2 * Real.sqrt Real.pi)) 0 := by fun_prop
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have ht' : Tendsto (fun d : ℝ => Real.exp (d ^ 3 / 12) /
      (2 * Real.sqrt Real.pi)) (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
    convert ht using 1; norm_num
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (physical_airy_gaussian_square_pairing d hd).2.symm


/-- The positive half of the Gaussian pairing vanishes after square-root
scaling. The estimate uses `physical_airy_gaussian_square_pairing` at `d = 1`
as an integrable majorant, in the analytic derivation for Dauvergne–Virág §5,
Lemmas 5.1–5.2. -/
theorem tendsto_physical_airy_gaussian_positive :
    Tendsto (fun d : ℝ => Real.sqrt d *
      (∫ s in Ioi (0 : ℝ), Real.exp (d * s) * physicalAiryProfile s ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  let f := fun d s : ℝ => Real.exp (d * s) * physicalAiryProfile s ^ 2
  let M := ∫ s in Ioi (0 : ℝ), f 1 s
  have hM_int : IntegrableOn (f 1) (Ioi 0) :=
    (physical_airy_gaussian_square_pairing 1 zero_lt_one).1.integrableOn
  have hbound (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
      0 ≤ ∫ s in Ioi (0 : ℝ), f d s ∧ ∫ s in Ioi (0 : ℝ), f d s ≤ M := by
    have hd_int : IntegrableOn (f d) (Ioi 0) :=
      (physical_airy_gaussian_square_pairing d hd).1.integrableOn
    constructor
    · apply integral_nonneg_of_ae
      filter_upwards with s
      exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    · apply setIntegral_mono_on hd_int hM_int measurableSet_Ioi
      intro s hs
      dsimp [f]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hd1 (le_of_lt hs)
  have hsqrt : Tendsto (fun d : ℝ => Real.sqrt d * M) (𝓝[>] 0) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const M
    simpa only [Real.sqrt_zero, zero_mul] using ht
  apply squeeze_zero' _ _ hsqrt
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with d hd hd1
    exact mul_nonneg (Real.sqrt_nonneg _) (hbound d hd hd1.le).1
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with d hd hd1
    exact mul_le_mul_of_nonneg_left (hbound d hd hd1.le).2 (Real.sqrt_nonneg _)


/-- The negative half of the scaled Gaussian pairing has the full Gaussian
limit. This follows from `tendsto_physical_airy_gaussian_square_pairing` and
`tendsto_physical_airy_gaussian_positive`, in the analytic normalization for
Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem tendsto_physical_airy_gaussian_negative :
    Tendsto (fun d : ℝ => Real.sqrt d *
      (∫ s in Iio (0 : ℝ), Real.exp (d * s) * physicalAiryProfile s ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have ht := tendsto_physical_airy_gaussian_square_pairing.sub
    tendsto_physical_airy_gaussian_positive
  have ht' : Tendsto (fun d : ℝ => Real.sqrt d *
      (∫ s : ℝ, Real.exp (d * s) * physicalAiryProfile s ^ 2) -
      Real.sqrt d * (∫ s in Ioi (0 : ℝ),
        Real.exp (d * s) * physicalAiryProfile s ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
    simpa only [sub_zero] using ht
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hi := (physical_airy_gaussian_square_pairing d hd).1
  have hsplit := integral_add_compl (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ))) hi
  rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hsplit
  rw [← hsplit]
  ring


/-- The negative diagonal derivative is the squared profile, by the Airy ODE
and `physical_airy_kernel_diagonal`. This identity is an analytic derivation
for Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem hasDerivAt_physical_airy_diagonal_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => physicalAirySpectralKernel 0 (-t) (-t))
      (physicalAiryProfile (-x) ^ 2) x := by
  have hA : HasDerivAt (fun t : ℝ => physicalAiryProfile (-t))
      (-deriv physicalAiryProfile (-x)) x := by
    have ha : HasDerivAt physicalAiryProfile (deriv physicalAiryProfile (-x)) (-x) :=
      (hasDerivAt_airyContour_physical (-x)).2.2.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ha.comp x (hasDerivAt_id x).neg
  have hAp : HasDerivAt (fun t : ℝ => deriv physicalAiryProfile (-t))
      (x * physicalAiryProfile (-x)) x := by
    have ha : HasDerivAt (deriv physicalAiryProfile)
        (-x * physicalAiryProfile (-x)) (-x) :=
      (hasDerivAt_deriv_airyContour_physical (-x)).2.2.2
    convert ha.comp x (hasDerivAt_id x).neg using 1
    · rfl
    · ring
  have hdiag : (fun t : ℝ => physicalAirySpectralKernel 0 (-t) (-t)) =
      (fun t : ℝ => deriv physicalAiryProfile (-t) ^ 2 +
        t * physicalAiryProfile (-t) ^ 2) := by
    funext t
    rw [(physical_airy_kernel_diagonal (-t)).2]
    ring
  rw [hdiag]
  convert (hAp.pow 2).add ((hasDerivAt_id x).mul (hA.pow 2)) using 1
  · rfl
  · simp only [Pi.pow_apply, id_eq]
    ring

/-- Linear growth of the negative physical diagonal, from
`physical_airy_kernel_diagonal`, `physicalAiryProfile_negative_argument_squared_bounds`,
and compact continuity. -/
theorem physical_airy_negative_diagonal_linear_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      |physicalAirySpectralKernel 0 (-x) (-x)| ≤ C * (1 + Real.sqrt x) := by
  obtain ⟨B, hB, hbounds⟩ := physicalAiryProfile_negative_argument_squared_bounds
  let F := fun x : ℝ => physicalAirySpectralKernel 0 (-x) (-x)
  have hFcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hasDerivAt_physical_airy_diagonal_neg x).continuousAt
  have hcompact : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |F x| ≤ M := by
    have hnonempty : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty (hFcont.abs.continuousOn)
    refine ⟨|F x₀|, abs_nonneg _, ?_⟩
    intro x hx
    exact hmax hx
  obtain ⟨M, hM, hMbound⟩ := hcompact
  refine ⟨M + 2 * B + 1, by positivity, ?_⟩
  intro x hx
  by_cases hsmall : x ≤ 1
  · have hmem : x ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith
    have hb := hMbound x hmem
    change |physicalAirySpectralKernel 0 (-x) (-x)| ≤ _
    exact hb.trans (by nlinarith [Real.sqrt_nonneg x, hM])
  · have hx1 : 1 ≤ x := le_of_lt (lt_of_not_ge hsmall)
    change |physicalAirySpectralKernel 0 (-x) (-x)| ≤ _
    rw [(physical_airy_kernel_diagonal (-x)).2]
    have hp := (hbounds x hx1).1
    have hd := (hbounds x hx1).2
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hxpow : x ^ (1 / 2 : ℝ) = Real.sqrt x := by rw [Real.sqrt_eq_rpow]
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hmul : x * x ^ (-(1 / 2) : ℝ) = Real.sqrt x := by
      calc
        x * x ^ (-(1 / 2) : ℝ) = x ^ (1 : ℝ) * x ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_one]
        _ = Real.sqrt x := by rw [← Real.rpow_add hxpos, ← hxpow]; norm_num
    have hprofile := mul_le_mul_of_nonneg_left hp hx
    rw [show x * (B * x ^ (-(1 / 2) : ℝ)) = B * (x * x ^ (-(1 / 2) : ℝ)) by ring,
      hmul] at hprofile
    rw [neg_mul, sub_neg_eq_add, abs_of_nonneg (by positivity)]
    rw [hxpow] at hd
    nlinarith [mul_nonneg hM hs]

/-- The exponentially weighted negative diagonal is integrable on the positive
half-line and vanishes at infinity. The linear majorant is
`physical_airy_negative_diagonal_linear_bound`. -/
theorem physical_airy_negative_diagonal_gaussian_boundary (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => Real.exp (-d * x) *
      physicalAirySpectralKernel 0 (-x) (-x)) (Ioi 0) ∧
    Tendsto (fun x : ℝ => Real.exp (-d * x) *
      physicalAirySpectralKernel 0 (-x) (-x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := physical_airy_negative_diagonal_linear_bound
  let F := fun x : ℝ => physicalAirySpectralKernel 0 (-x) (-x)
  have hFcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hasDerivAt_physical_airy_diagonal_neg x).continuousAt
  have hf : Continuous (fun x : ℝ => Real.exp (-d * x) * F x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hFcont
  let M := fun x : ℝ => C * (2 * Real.exp (-d * x) + x * Real.exp (-d * x))
  -- The same majorant controls integrability and both signs of the boundary term.
  have habs (x : ℝ) (hx : 0 ≤ x) : |Real.exp (-d * x) * F x| ≤ M x := by
    have hsqrt : Real.sqrt x ≤ 1 + x := by
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      Real.exp (-d * x) * |F x| ≤ Real.exp (-d * x) * (C * (1 + Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left (hbound x hx) (Real.exp_nonneg _)
      _ ≤ Real.exp (-d * x) * (C * (2 + x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hC) (Real.exp_nonneg _)
      _ = M x := by dsimp [M]; ring
  have h0 : Integrable (fun x : ℝ => Real.exp (-d * x)) (volume.restrict (Ioi 0)) := by
    have h : IntegrableOn (fun x : ℝ => x ^ (0 : ℝ) * Real.exp (-d * x ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (by norm_num) zero_lt_one hd
    refine Integrable.congr h ?_
    filter_upwards with x
    simp only [Real.rpow_zero, Real.rpow_one, one_mul]
  have h1 : Integrable (fun x : ℝ => x * Real.exp (-d * x)) (volume.restrict (Ioi 0)) := by
    have h : IntegrableOn (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-d * x ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) zero_lt_one hd
    refine Integrable.congr h ?_
    filter_upwards with x
    simp only [Real.rpow_one]
  have hM : Integrable M (volume.restrict (Ioi 0)) :=
    ((h0.const_mul 2).add h1).const_mul C
  constructor
  · apply hM.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with x hx
    exact (Real.norm_eq_abs _).trans_le (habs x (le_of_lt hx))
  · have ht0 : Tendsto (fun x : ℝ => Real.exp (-d * x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_zero, one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 d hd
    have ht1 : Tendsto (fun x : ℝ => x * Real.exp (-d * x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd
    have htM : Tendsto M atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add] using (((ht0.const_mul 2).add ht1).const_mul C)
    have htNeg : Tendsto (fun x => -M x) atTop (𝓝 0) := by
      simpa only [neg_zero] using htM.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' htNeg htM
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (abs_le.mp (habs x hx)).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (abs_le.mp (habs x hx)).2

/-- Reflection of the negative half of `physical_airy_gaussian_square_pairing`,
used in the analytic normalization for Dauvergne–Virág §5, Lemmas 5.1–5.2. -/
theorem physical_airy_gaussian_reflected_square (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2)
      (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2) =
      ∫ s in Iio (0 : ℝ), Real.exp (d * s) * physicalAiryProfile s ^ 2 := by
  let f := fun s : ℝ => Real.exp (d * s) * physicalAiryProfile s ^ 2
  have hi : IntegrableOn f (Iio 0) := (physical_airy_gaussian_square_pairing d hd).1.integrableOn
  constructor
  · have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Iio 0)).2 hi
    simpa only [Set.neg_preimage, Set.neg_Iio, neg_zero, Function.comp_def, f, mul_neg,
      neg_mul] using h
  · have h := integral_comp_neg_Ioi 0 f
    rw [integral_Iic_eq_integral_Iio] at h
    simpa only [neg_zero, f, mul_neg, neg_mul] using h

/-- The reflected negative-half pairing has the Gaussian square limit, by
`tendsto_physical_airy_gaussian_negative`. -/
theorem tendsto_physical_airy_gaussian_reflected_square :
    Tendsto (fun d : ℝ => Real.sqrt d *
      (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  apply tendsto_physical_airy_gaussian_negative.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [(physical_airy_gaussian_reflected_square d hd).2]

/-- The weighted negative diagonal and square satisfy the half-line
integration-by-parts identity, using
`hasDerivAt_physical_airy_diagonal_neg` and
`physical_airy_negative_diagonal_gaussian_boundary`. -/
theorem physical_airy_negative_diagonal_gaussian_integration_by_parts
    (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2) (Ioi 0) ∧
    IntegrableOn (fun x : ℝ => Real.exp (-d * x) *
      physicalAirySpectralKernel 0 (-x) (-x)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) * physicalAiryProfile (-x) ^ 2) =
      -physicalAirySpectralKernel 0 0 0 +
        d * (∫ x in Ioi (0 : ℝ), Real.exp (-d * x) *
          physicalAirySpectralKernel 0 (-x) (-x)) := by
  let u := fun x : ℝ => Real.exp (-d * x)
  let v := fun x : ℝ => physicalAirySpectralKernel 0 (-x) (-x)
  let u' := fun x : ℝ => -d * u x
  let v' := fun x : ℝ => physicalAiryProfile (-x) ^ 2
  have hu (x : ℝ) : HasDerivAt u (u' x) x := by
    simpa only [u, u', id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id x).const_mul (-d)).exp)
  have hv (x : ℝ) : HasDerivAt v (v' x) x :=
    hasDerivAt_physical_airy_diagonal_neg x
  obtain ⟨hi, hinfty⟩ := physical_airy_negative_diagonal_gaussian_boundary d hd
  have hs : IntegrableOn (u * v') (Ioi 0) :=
    (physical_airy_gaussian_reflected_square d hd).1
  have heq : u' * v = fun x => -d * (u x * v x) := by
    funext x
    simp only [Pi.mul_apply, u', mul_assoc]
  have hderiv_int : IntegrableOn (u' * v) (Ioi 0) := by
    rw [heq]
    exact hi.const_mul (-d)
  -- At zero the weight is one. At infinity the weighted diagonal tends to zero.
  have hzero : Tendsto (u * v) (𝓝[>] 0) (𝓝 (physicalAirySpectralKernel 0 0 0)) := by
    have ht := ((hu 0).continuousAt.mul (hv 0).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [Pi.mul_apply, u, v, mul_zero, Real.exp_zero, one_mul, neg_zero] using ht
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x _ => hu x) (fun x _ => hv x) hs hderiv_int hzero hinfty
  rw [show (fun x => u' x * v x) = fun x => -d * (u x * v x) from heq,
    integral_const_mul, zero_sub, neg_mul, sub_neg_eq_add] at hparts
  exact ⟨hs, hi, hparts⟩

end
end PathLaws
