/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.MollificationLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Truncation
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Tilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.FullCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.ZeroTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Reference
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Normalization
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Weight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.IntegralDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.SmoothingIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.SlopeIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.SmoothingDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.MollifiedEnvironment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.ModelDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Partition
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Z
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.F
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.TruncatedF
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Density
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.TruncatedQ
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Q
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.V
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.G
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.TerminalProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.EntranceProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.TopProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.BottomProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.UpperVariables
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.LowerVariables
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.CornerVariables
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.FourPoint
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PairingIntegrand
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.ReplicaMeasure
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PairingKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.LimitKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.FreeEnergyVector
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.LevelZeroMarks
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.CompactError
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PolynomialEnvelope
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.PolynomialModel
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.Envelope
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.CompactMaximum
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.IsMollifier

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Basic aux -/

@[expose] public section

/-!
# One-jump exponential path integrals

Panel-approved definitions of general path-functionals
for Z, `eq:reference`, `eq:H`, `eq:Z`, `eq:Q`, `eq:top`, `eq:vertical`,
`eq:mollification`, `eq:covariance-kernel`, and R, `Beps_path`, `int_uc`, `conv_Z`.
The normalization and terminal point mass are the printed conventions (ZH-E1).
All logarithms and quotients live on the actual positive-integral domain.
The domain includes the truncations and tilts used in R, `def_ZR`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOneLevel





































































































end PathLaws.StationaryOneLevel

namespace PathLaws.StationaryOneLevel

/-- Positivity and integrability on the actual domain; Z, `eq:Z`, R, `def_ZR`. -/
theorem partition_pos_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k :
  Fin 2)
    (R : Truncation) (ℓ : Tilt β) :
    Integrable (weight β (environment M ε) x k R ℓ) (reference β k) ∧
      0 < partition M ε x k R ℓ := by
  -- The model domain supplies the original and each positive-scale domain.
  have hd : integral_domain β (environment M ε) := by
    unfold environment
    split
    · exact M.property.2.1
    · exact (M.property.2.2 _).choose_spec
  exact hd x k R ℓ

/-- The truncated weight is nonnegative; R, `def_ZR`. -/
theorem weight_nonneg (β : PositiveReal) (B : Environment) (x : ℝ) (k : Fin 2)
    (R : Truncation) (ℓ : Tilt β) (γ : ℝ) : 0 ≤ weight β B x k R ℓ γ := by
  unfold weight
  exact mul_nonneg (Real.exp_nonneg _) (by split <;> norm_num)

/-- The normalized endpoint measures are probabilities; Z, `eq:Q`. -/
theorem truncatedQ_probability_provider {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) (ε : ℝ≥0) (x
  : ℝ) (k : Fin 2)
    (R : Truncation) (ℓ : Tilt β) :
    Integrable (density M ε x k R ℓ) (reference β k) ∧
      IsProbabilityMeasure (truncatedQ M ε x k R ℓ) := by
  obtain ⟨hi, hp⟩ := partition_pos_provider M ε x k R ℓ
  -- A positive finite normalization preserves integrability and nonnegativity.
  have hdi : Integrable (density M ε x k R ℓ) (reference β k) :=
    (hi.const_mul (normalization β k)).div_const _
  have hdn : ∀ γ, 0 ≤ density M ε x k R ℓ γ := fun γ =>
    div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (weight_nonneg β _ x k R ℓ γ)) hp.le
  have hmass : (∫ γ, density M ε x k R ℓ γ ∂reference β k) = 1 := by
    unfold density
    rw [integral_div, integral_const_mul]
    exact div_self hp.ne'
  -- Integrating the normalized density gives total mass one.
  refine ⟨hdi, ⟨?_⟩⟩
  change ((reference β k).withDensity _ Set.univ) = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hdn), hmass,
    ENNReal.ofReal_one]

/-- Rescaling the smooth compactly supported kernel gives the derivative
used in pinned ZH-E6 §7.3, (4). -/
theorem mollifier_kernel_calculus (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal) :
    let k : ℝ → ℝ := fun r => ε.val⁻¹ * φ (r / ε.val)
    let d : ℝ → ℝ := fun r => (ε.val⁻¹) ^ 2 * deriv φ (r / ε.val)
    HasCompactSupport k ∧ ContDiff ℝ 1 k ∧ HasCompactSupport d ∧ Continuous d ∧ deriv k = d := by
  let k : ℝ → ℝ := fun r => ε.val⁻¹ * φ (r / ε.val)
  let d : ℝ → ℝ := fun r => (ε.val⁻¹) ^ 2 * deriv φ (r / ε.val)
  -- Rescaling preserves smoothness and compact support, and gives the printed derivative.
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hk : ContDiff ℝ 1 k :=
    contDiff_const.mul (hφ1.comp (contDiff_id.div_const ε.val))
  have hkc : HasCompactSupport k := by
    have h := hφ.2.2.1.comp_homeomorph (Homeomorph.mulRight₀ ε.val⁻¹ (inv_ne_zero ε.property.ne'))
    exact (show HasCompactSupport (fun r => φ (r / ε.val)) by
      simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using h).mul_left
  have hd : deriv k = d := by
    funext r
    have hder := ((hφ1.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp r
      ((hasDerivAt_id r).div_const ε.val)).const_mul ε.val⁻¹
    have he : HasDerivAt k (ε.val⁻¹ * (deriv φ (r / ε.val) * (1 / ε.val))) r := by
      simpa only [Function.comp_apply, id_eq] using hder
    exact he.deriv.trans (by dsimp only [d]; ring)
  have hdc : HasCompactSupport d := hd ▸ hkc.deriv
  have hdcnt : Continuous d := hd ▸ hk.continuous_deriv (by norm_num)
  exact ⟨hkc, hk, hdc, hdcnt, hd⟩

/-- The convolution versions are jointly continuous in the continuous input
paths and space, with the displayed spatial derivative; pinned ZH-E6 §7.3, (4), §7.6. -/
theorem continuous_mollification_provider (φ : ℝ → ℝ) (hφ : is_mollifier φ) (ε : PositiveReal) :
    (∀ (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ),
      Integrable (smoothingIntegrand φ ε (fun j u => B j u) i t) ∧
      Integrable (slopeIntegrand φ ε (fun j u => B j u) i t)) ∧
    Continuous (fun z : (Fin 2 → C(ℝ, ℝ)) × ℝ =>
      fun i => ∫ r, smoothingIntegrand φ ε (fun j u => z.1 j u) i z.2 r) ∧
    Continuous (fun z : (Fin 2 → C(ℝ, ℝ)) × ℝ =>
      fun i => ∫ r, slopeIntegrand φ ε (fun j u => z.1 j u) i z.2 r) ∧
    ∀ (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ),
      HasDerivAt (fun u => ∫ r, smoothingIntegrand φ ε (fun j v => B j v) i u r)
        (∫ r, slopeIntegrand φ ε (fun j v => B j v) i t r) t := by
  let k : ℝ → ℝ := fun r => ε.val⁻¹ * φ (r / ε.val)
  let d : ℝ → ℝ := fun r => (ε.val⁻¹) ^ 2 * deriv φ (r / ε.val)
  obtain ⟨hkc, hk, hdc, hdcnt, hd⟩ := mollifier_kernel_calculus φ hφ ε
  have hint (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ) :
      Integrable (smoothingIntegrand φ ε (fun j u => B j u) i t) ∧
      Integrable (slopeIntegrand φ ε (fun j u => B j u) i t) := by
    constructor
    · exact (hk.continuous.mul (((B i).continuous.comp (continuous_const.sub continuous_id)).sub
        ((B i).continuous.comp continuous_id.neg))).integrable_of_hasCompactSupport hkc.mul_right
    · exact (convolutionExistsAt_iff_integrable_swap (L := ContinuousLinearMap.mul ℝ ℝ)).mp
        (hdc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hdcnt (B
          i).continuous.locallyIntegrable t)
  -- The second convolution form puts the support on a fixed compact set.
  have hslope (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ) :
      (∫ r, slopeIntegrand φ ε (fun j u => B j u) i t r) = ∫ r, d r * B i (t - r) := by
    have h := integral_sub_left_eq_self (fun r => d r * B i (t - r)) volume t
    simpa only [sub_sub_cancel, d, slopeIntegrand] using h
  have hparam (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (i : Fin 2) :
      Continuous (fun z : (Fin 2 → C(ℝ, ℝ)) × ℝ => ∫ r, f r * z.1 i (z.2 - r)) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support hfc
    · apply Continuous.continuousOn
      change Continuous (fun z : ((Fin 2 → C(ℝ, ℝ)) × ℝ) × ℝ => f z.2 * z.1.1 i (z.1.2 - z.2))
      fun_prop
    · intro z r _ hr
      rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]
  have hbase (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (i : Fin 2) :
      Continuous (fun B : Fin 2 → C(ℝ, ℝ) => ∫ r, f r * B i (-r)) := by
    have h := (hparam f hf hfc i).comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
    change Continuous (fun B : Fin 2 → C(ℝ, ℝ) => ∫ r, f r * B i (0 - r)) at h
    simpa only [zero_sub] using h
  have hsmooth (B : Fin 2 → C(ℝ, ℝ)) (i : Fin 2) (t : ℝ) :
      (∫ r, smoothingIntegrand φ ε (fun j u => B j u) i t r) =
        (∫ r, k r * B i (t - r)) - ∫ r, k r * B i (-r) := by
    simp only [smoothingIntegrand, mul_sub]
    rw [integral_sub]
    · exact (hk.continuous.mul ((B i).continuous.comp (continuous_const.sub
      continuous_id))).integrable_of_hasCompactSupport hkc.mul_right
    · exact (hk.continuous.mul ((B i).continuous.comp
      continuous_id.neg)).integrable_of_hasCompactSupport hkc.mul_right
  refine ⟨hint, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    simp_rw [hsmooth]
    exact (hparam k hk.continuous hkc i).sub ((hbase k hk.continuous hkc i).comp continuous_fst)
  · apply continuous_pi
    intro i
    simp_rw [hslope]
    exact hparam d hdcnt hdc i
  · intro B i t
    -- Differentiate the compactly supported kernel, then subtract the pinning constant.
    have h := (hkc.hasDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) hk
      (B i).continuous.locallyIntegrable t).sub_const (∫ r, k r * B i (-r))
    simp_rw [hsmooth, hslope]
    simpa only [convolution, ContinuousLinearMap.mul_apply', hd, convolution_mul_swap] using h

end PathLaws.StationaryOneLevel

namespace PathLaws

/-- Young's inequality at exponent three quarters, with a quartic remainder;
pinned ZH-E6 (5a). -/
theorem mul_rpow_three_quarters_le (a δ t : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (ht : 0 ≤ t) :
    a * t ^ (3 / 4 : ℝ) ≤ δ * t + a ^ 4 / δ ^ 3 := by
  have had : 0 ≤ a / δ := div_nonneg ha hδ.le
  by_cases hsmall : t ≤ (a / δ) ^ 4
  · have hp := Real.rpow_le_rpow ht hsmall (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [← Real.rpow_natCast_mul had] at hp
    norm_num at hp
    have he : a * (a / δ) ^ 3 = a ^ 4 / δ ^ 3 := by field_simp
    exact (mul_le_mul_of_nonneg_left hp ha).trans
      (he.le.trans (le_add_of_nonneg_left (mul_nonneg hδ.le ht)))
  · have hp := Real.rpow_le_rpow (pow_nonneg had _) (le_of_not_ge hsmall)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast_mul had] at hp
    norm_num at hp
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hp)
      (Real.rpow_nonneg ht (3 / 4 : ℝ))
    have he : t ^ (1 / 4 : ℝ) * δ * t ^ (3 / 4 : ℝ) = δ * t := by
      rw [mul_comm (t ^ (1 / 4 : ℝ)) δ, mul_assoc,
        ← Real.rpow_add' ht (by norm_num : (1 / 4 : ℝ) + 3 / 4 ≠ 0),
        show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    exact (hm.trans_eq he).trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg ha _) (pow_nonneg
      hδ.le _)))

/-- Densities transform by the inverse of a measurable equivalence; the
change of variables used in Z `eq:mixed-sign-identification`. -/
theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun x => f (e.symm x)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, e.restrict_map]
  simpa only [Function.comp_apply, e.symm_apply_apply] using
    (lintegral_map (μ := μ.restrict (e ⁻¹' s)) (hf.comp e.symm.measurable) e.measurable).symm

/-- A Gaussian upper tail gives every linear exponential moment by the tail
integral; R `B_poly`, pinned ZH-E6 (2)–(3). -/
theorem integrable_exp_of_gaussian_upper_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : AEMeasurable X P) (hX0 : ∀ ω, 0 ≤ X ω)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ t : ℝ, 1 ≤ t →
      P {ω | t < X ω} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2))) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * X ω)) P := by
  by_cases ha : a ≤ 0
  · -- For a nonpositive parameter, the exponential is bounded by one.
    apply (integrable_const (1 : ℝ)).mono' (hX.const_mul a).exp.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha (hX0 ω))
  have ha0 : 0 < a := lt_of_not_ge ha
  let D := C + Real.exp c
  have hD : 0 < D := add_pos hC (Real.exp_pos _)
  -- Enlarge the tail constant once to cover levels below one as well.
  have htall (t : ℝ) (ht : 0 < t) :
      P {ω | t < X ω} ≤ ENNReal.ofReal (D * Real.exp (-c * t ^ 2)) := by
    by_cases ht1 : 1 ≤ t
    · exact (htail t ht1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
          (Real.exp_nonneg _)))
    · have ht1' : t < 1 := lt_of_not_ge ht1
      have hs : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht, ht1']
      have he : 1 ≤ Real.exp c * Real.exp (-c * t ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith only [mul_nonneg hc.le hs])
      exact prob_le_one.trans (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (he.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _))))
  let g : ℝ → ℝ := fun t => a * Real.exp (a * t)
  have hg (t : ℝ) : 0 ≤ g t := mul_nonneg ha0.le (Real.exp_nonneg _)
  have hgc : Continuous g := by dsimp only [g]; fun_prop
  have hi (x : ℝ) : (∫ t in 0..x, g t) = Real.exp (a * x) - 1 := by
    have hd (t : ℝ) : HasDerivAt (fun u => Real.exp (a * u)) (g t) t := by
      convert ((hasDerivAt_id t).const_mul a).exp using 1 <;> simp [g, mul_comm]
    simpa only [mul_zero, Real.exp_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hgc.intervalIntegrable 0 x)
  -- Completing the square supplies an integrable Gaussian majorant.
  let A := D * a * Real.exp (a ^ 2 / (2 * c))
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hD.le ha0.le) (Real.exp_nonneg _)
  have hmajor : Integrable (fun t : ℝ => A * Real.exp (-(c / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul A
  have hb (t : ℝ) : D * Real.exp (-c * t ^ 2) * g t ≤
      A * Real.exp (-(c / 2) * t ^ 2) := by
    have hsq := sq_nonneg (c * t - a)
    have he : -c * t ^ 2 + a * t ≤ a ^ 2 / (2 * c) - (c / 2) * t ^ 2 := by
      apply (mul_le_mul_iff_left₀ (show 0 < 2 * c by positivity)).mp
      field_simp
      nlinarith only [hsq]
    calc
      _ = D * a * Real.exp (-c * t ^ 2 + a * t) := by
        dsimp only [g]; rw [Real.exp_add]; ring
      _ ≤ D * a * Real.exp (a ^ 2 / (2 * c) - (c / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hD.le ha0.le)
      _ = _ := by
        dsimp only [A]
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  have hfinite : (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω) - 1) ∂P) < ∞ := by
    simp_rw [← hi]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall hX0) hX
      (fun t _ => hgc.intervalIntegrable 0 t) (Eventually.of_forall hg)]
    apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun t => mul_nonneg hA (Real.exp_nonneg _))).1
        (hmajor.integrableOn (s := Ioi 0)).2)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      _ ≤ ENNReal.ofReal (D * Real.exp (-c * t ^ 2)) * ENNReal.ofReal (g t) :=
        mul_le_mul' (htall t ht) le_rfl
      _ = ENNReal.ofReal (D * Real.exp (-c * t ^ 2) * g t) :=
        (ENNReal.ofReal_mul (mul_nonneg hD.le (Real.exp_nonneg _))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hb t)
  have hminus : Integrable (fun ω => Real.exp (a * X ω) - 1) P :=
    ⟨((hX.const_mul a).exp.sub_const 1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω =>
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha0.le (hX0 ω))))).2 hfinite⟩
  exact (hminus.add (integrable_const (1 : ℝ))).congr
    (Eventually.of_forall fun ω => sub_add_cancel _ _)

end PathLaws
