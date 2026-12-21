/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedKernel
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.MixtureDomain
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Family
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Normalizer
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Density
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Law
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Insertion
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Theta
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Psi
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedGradientTest
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.TestPartial
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerTest
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerHorizontalPartial
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CornerVerticalPartial
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Cylinder
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CylinderValue
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.CylinderGradient
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.HasMalliavinDerivative
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Noise
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.EnergyTest
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.SpatialTest
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Profile
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.SpatialProfile
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Reconstruct
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.LevelProfile
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.PsiIntegrable
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.KH.Provider.ExponentialMixture.PsiIntegrable

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Exponential.MixtureAux
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.Real
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.IntegrationByParts.Directional
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Mixture -/

@[expose] public section

/-!
# Bounded exponential mixtures and the Gaussian Sobolev domain

Providers and literal approved definitions. General ingredients for
C0 and Z, `lem:Gaussian-IBP`, `lem:mollified-ibp`. Mixtures are defined on their
positive integral domain. The Sobolev relation is the graph closure of the
ordinary cylindrical gradient, rather than an assumed integration-by-parts
identity. There is no imported Malliavin Sobolev object in the current API.
-/

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis.ExponentialMixture
















/-- Every bounded insertion has finite positive exponential normalizers (C0).
This produces the domain guard for Z, `lem:mollified-ibp`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem bounded_kernel_domain_provider {T : Type*} [MeasurableSpace T] (ν : Measure T)
  [IsProbabilityMeasure ν]
    (k : BoundedKernel T) : mixture_domain ν k.val := by
  intro b
  obtain ⟨C, hC⟩ := k.property.2
  -- A deterministic exponential bound gives integrability on a probability space.
  have hi : Integrable (fun t => Real.exp (b * k.val t)) ν := by
    apply Integrable.mono' (integrable_const (Real.exp (|b| * |C|)))
      ((measurable_const.mul k.property.1).exp.aestronglyMeasurable)
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left ((hC t).trans (le_abs_self C)) (abs_nonneg _)))
  -- A strictly positive integrand has strictly positive integral.
  exact ⟨hi, integral_exp_pos hi⟩

/-- Differentiate the unnormalized bounded mixture; C0 for
Z, `lem:mollified-ibp`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem normalizer_hasDerivAt_provider {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family
  ν) (b : ℝ) :
    Integrable (fun t => K.val.val t * Real.exp (b * K.val.val t)) ν ∧
      HasDerivAt (normalizer K)
        (∫ t, K.val.val t * Real.exp (b * K.val.val t) ∂ν) b := by
  -- Differentiate under the integral with the bounded kernel as insertion.
  change Integrable (fun t => K.val.val t * Real.exp (b * K.val.val t)) ν ∧
    HasDerivAt (fun c => ∫ t, Real.exp (c * K.val.val t) ∂ν)
      (∫ t, K.val.val t * Real.exp (b * K.val.val t) ∂ν) b
  simpa only [one_mul] using
    bounded_exp_integral_hasDerivAt K.val.property.1 (measurable_const (a := (1 : ℝ)))
      K.val.property.2 ⟨1, fun _ => by norm_num⟩ (fun c => (K.property c).1) b

/-- A bounded mixture numerator differentiates by inserting the kernel;
C0 for Z, `lem:mollified-ibp`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem numerator_hasDerivAt_provider
    {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (f : BoundedKernel T) (b : ℝ) :
    (∀ c : ℝ, Integrable (fun t => f.val t * Real.exp (c * K.val.val t)) ν) ∧
    Integrable (fun t => f.val t * K.val.val t * Real.exp (b * K.val.val t)) ν ∧
    HasDerivAt (fun c => ∫ t, f.val t * Real.exp (c * K.val.val t) ∂ν)
      (∫ t, f.val t * K.val.val t * Real.exp (b * K.val.val t) ∂ν) b := by
  -- The bounded factor preserves integrability at every parameter.
  have hi := fun c => integrable_bounded_mul_exp f.property.1 f.property.2 c
    (K.property c).1
  -- A common local majorant justifies differentiating the numerator.
  exact ⟨hi, bounded_exp_integral_hasDerivAt K.val.property.1 f.property.1
    K.val.property.2 f.property.2 (fun c => (K.property c).1) b⟩

/-- Differentiating a normalized Gibbs density subtracts its mean insertion;
C0 for Z, `eq:bulk-cancellation`, `eq:terminal-cancellation`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem density_hasDerivAt_provider {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν)
  (b : ℝ) (t : T) :
    Integrable (fun u => K.val.val u * density K b u) ν ∧
      HasDerivAt (fun c => density K c t)
        (density K b t * (K.val.val t - ∫ u, K.val.val u * density K b u ∂ν)) b := by
  have hn := normalizer_hasDerivAt_provider K b
  have hpos : normalizer K b ≠ 0 := (K.property b).2.ne'
  -- Dividing the inserted numerator by the positive normalizer is integrable.
  have hi : Integrable (fun u => K.val.val u * density K b u) ν := by
    simpa only [density, ← mul_div_assoc] using hn.1.div_const (normalizer K b)
  have hmean : (∫ u, K.val.val u * density K b u ∂ν) =
      (∫ u, K.val.val u * Real.exp (b * K.val.val u) ∂ν) / normalizer K b := by
    simp only [density, ← mul_div_assoc, integral_div]
  -- Apply the ordinary quotient rule and collect the centered insertion.
  refine ⟨hi, ?_⟩
  have he : HasDerivAt (fun c => Real.exp (c * K.val.val t))
      (K.val.val t * Real.exp (b * K.val.val t)) b := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      ((hasDerivAt_id b).mul_const (K.val.val t)).exp
  convert he.div hn.2 hpos using 1
  · rfl
  · rw [hmean, density]
    field_simp

/-- The quotient derivative is the covariance of two insertions;
C0 for Z, `lem:mollified-ibp`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem quotient_hasDerivAt_provider
    {T : Type*} [MeasurableSpace T] {ν : Measure T} (K : Family ν) (f : BoundedKernel T) (b : ℝ) :
    (∀ c : ℝ, Integrable (fun t => f.val t * density K c t) ν) ∧
    Integrable (fun t => K.val.val t * density K b t) ν ∧
    Integrable (fun t => f.val t * K.val.val t * density K b t) ν ∧
    HasDerivAt (fun c => ∫ t, f.val t * density K c t ∂ν)
      ((∫ t, f.val t * K.val.val t * density K b t ∂ν) -
        (∫ t, f.val t * density K b t ∂ν) *
          (∫ t, K.val.val t * density K b t ∂ν)) b := by
  have hn := numerator_hasDerivAt_provider K f b
  have hd := normalizer_hasDerivAt_provider K b
  have hpos : normalizer K b ≠ 0 := (K.property b).2.ne'
  -- Each normalized insertion is an integrable numerator divided by a constant.
  have hi (c : ℝ) : Integrable (fun t => f.val t * density K c t) ν := by
    simpa only [density, ← mul_div_assoc] using (hn.1 c).div_const (normalizer K c)
  have hk : Integrable (fun t => K.val.val t * density K b t) ν := by
    simpa only [density, ← mul_div_assoc] using hd.1.div_const (normalizer K b)
  have hfk : Integrable (fun t => f.val t * K.val.val t * density K b t) ν := by
    simpa only [density, ← mul_div_assoc] using hn.2.1.div_const (normalizer K b)
  refine ⟨hi, hk, hfk, ?_⟩
  -- The quotient rule yields the difference between the joint and product means.
  simp only [density, ← mul_div_assoc, integral_div]
  convert hn.2.2.div hd.2 hpos using 1
  field_simp
  simp only [mul_comm]

/-- The logarithmic normalizer derivative is the mean insertion;
C0 for Z, `lem:mollified-ibp`. Pinned ZH-E6 §7.5 and §8 C0. -/
theorem log_normalizer_hasDerivAt_provider {T : Type*} [MeasurableSpace T] {ν : Measure T} (K :
  Family ν) (b : ℝ) :
    Integrable (fun t => K.val.val t * density K b t) ν ∧
      HasDerivAt (fun c => Real.log (normalizer K c))
        (∫ t, K.val.val t * density K b t ∂ν) b := by
  have hn := normalizer_hasDerivAt_provider K b
  -- The domain guard supplies the nonzero denominator in the logarithm rule.
  have hpos : normalizer K b ≠ 0 := (K.property b).2.ne'
  refine ⟨?_, ?_⟩
  · simpa only [density, ← mul_div_assoc] using hn.1.div_const (normalizer K b)
  · simpa only [density, ← mul_div_assoc, integral_div] using hn.2.log hpos

end GaussianAnalysis.ExponentialMixture

namespace GaussianAnalysis









/-- The printed convolution equals the existing centered covariance primitive;
Z, `eq:mollification`, BI A1. -/
theorem psi_eq_covariancePrimitive_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) :
    psi φ ε = φ.covariancePrimitive ε := by
  obtain ⟨hs, he, hn, ht, hi, hm⟩ := φ.rescale_properties_provider ε
  have hp := even_probability_primitive hs he hn hi hm
  have htheta : Continuous (theta φ ε) := hp.2.1.continuous
  have hc : HasCompactSupport (φ.rescale ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ht
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hs.continuous
  -- Differentiating the primitive convolution gives the autocorrelation.
  have hd (r : ℝ) : HasDerivAt (psi φ ε) (φ.covariance ε r) r := by
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (s := Set.univ)
      (F := fun r z => theta φ ε (r - z) * φ.rescale ε z)
      (F' := fun r z => φ.rescale ε (r - z) * φ.rescale ε z)
      (bound := fun z => C * φ.rescale ε z)
      Filter.univ_mem
      (Eventually.of_forall fun r =>
        ((htheta.comp (continuous_const.sub continuous_id)).mul hs.continuous).aestronglyMeasurable)
      (psi_integrable φ ε r)
      (((hs.continuous.comp (continuous_const.sub continuous_id)).mul
        hs.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun z r _ => by
        rw [norm_mul, Real.norm_eq_abs (φ.rescale ε z), abs_of_nonneg (hn z)]
        exact mul_le_mul_of_nonneg_right (hC (r - z)) (hn z))
      (hi.const_mul C)
      (Eventually.of_forall fun z r _ => by
        simpa only [Function.comp_def, id_eq, mul_one] using!
          ((hp.2.2.2.1 (r - z)).comp r
            ((hasDerivAt_id r).sub_const z)).mul_const (φ.rescale ε z))
    convert hdiff.2 using 1
    · rfl
    · change (∫ z, φ.rescale ε z * φ.rescale ε (r - z)) =
        ∫ z, φ.rescale ε (r - z) * φ.rescale ε z
      apply integral_congr_ae
      exact Eventually.of_forall fun z => mul_comm _ _
  -- Oddness and evenness make the convolution vanish at the origin.
  have hz : psi φ ε 0 = 0 := by
    have hodd : (fun z => theta φ ε (0 - -z) * φ.rescale ε (-z)) =
        fun z => -(theta φ ε (0 - z) * φ.rescale ε z) := by
      funext z
      simp only [zero_sub, neg_neg, he z, show theta φ ε (-z) = -theta φ ε z from hp.2.2.1 z,
        neg_mul, neg_neg]
    have hi' := integral_neg_eq_self (fun z => theta φ ε (0 - z) * φ.rescale ε z) volume
    rw [hodd, integral_neg] at hi'
    change (∫ z, theta φ ε (0 - z) * φ.rescale ε z) = 0
    linarith only [hi']
  -- The two primitives have equal derivatives and the same value at zero.
  have hcov := (φ.covariancePrimitive_properties_provider ε).2.2.2.1
  have hconst := is_const_of_deriv_eq_zero
    (fun r => ((hd r).sub (hcov r)).differentiableAt)
    (fun r => by simpa only [sub_self] using ((hd r).sub (hcov r)).deriv)
  funext r
  have heq := hconst r 0
  change psi φ ε r - φ.covariancePrimitive ε r =
    psi φ ε 0 - φ.covariancePrimitive ε 0 at heq
  rw [hz, show φ.covariancePrimitive ε 0 = 0 by
    simp only [RealMollifier.covariancePrimitive, intervalIntegral.integral_same], sub_self] at heq
  exact sub_eq_zero.mp heq











-- ERRATUM ZH-E2: The logarithmic vertical pullback derivative is βg∂g, bounded by compact support.
/-- The vertical derivative of the corner pullback has a global bound;
Z, proof of `prop:Gaussian-Gamma-Stein`, `eq:corner-vertices`. -/
theorem corner_vertical_derivative_bound_provider {p m : ℕ} (f : CornerTest p m) (b : ℝ) :
    ∃ C : ℝ, ∀ z, |b * z.2 * cornerVerticalPartial f z| ≤ C := by
  -- The derivative remains compactly supported, as does its vertical pullback.
  have hs : HasCompactSupport (fun z => b * z.2 * cornerVerticalPartial f z) :=
    (f.property.2.1.fderiv_apply ℝ ((0, 0), 1)).mul_left
  -- Its continuous absolute value therefore has a global bound.
  have hc : Continuous (fun z => b * z.2 * cornerVerticalPartial f z) :=
    (continuous_const.mul continuous_snd).mul
      ((f.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨C, fun z => by simpa only [Real.norm_eq_abs] using hC z⟩

end GaussianAnalysis

namespace GaussianAnalysis.GaussianSobolev









/-- The Gaussian gradient is closed in the graph norm; pinned ZH-E6 §7.5,
equations (15)–(17). The limit pairs are actual `L²` functions. -/
theorem closed_graph_provider {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace Ω] (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (f : ℕ → Ω → ℝ) (D : ℕ → Ω → H)
    (hf : ∀ n, has_malliavin_derivative P W (f n) (D n))
    (g : Ω → ℝ) (Dg : Ω → H) (hg : MemLp g 2 P) (hDg : MemLp Dg 2 P)
    (hc : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0))
    (hDc : Tendsto (fun n => eLpNorm (D n - Dg) 2 P) atTop (𝓝 0)) :
    has_malliavin_derivative P W g Dg := by
  classical
  obtain ⟨_hMeas, _hGaussian, _hMean, _hLinear, _hCov⟩ := hW
  -- Represent the cylindrical graph in the product of the two actual L² spaces.
  let Core := {C : Cylinder H // MemLp (C.value W) 2 P ∧ MemLp (C.gradient W) 2 P}
  let pair : Core → Lp ℝ 2 P × Lp H 2 P := fun C =>
    (C.property.1.toLp (C.val.value W), C.property.2.toLp (C.val.gradient W))
  let S := Set.range pair
  have hmem (n : ℕ) :
      ((hf n).1.toLp (f n), (hf n).2.1.toLp (D n)) ∈ closure S := by
    obtain ⟨C, hC, hv, hd⟩ := (hf n).2.2
    have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k => (C k).value W) (fun k => (hC k).1) (f n) (hf n).1).mpr hv
    have hd' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k => (C k).gradient W) (fun k => (hC k).2) (D n) (hf n).2.1).mpr hd
    exact mem_closure_of_tendsto (hv'.prodMk_nhds hd')
      (Eventually.of_forall fun k => ⟨⟨C k, hC k⟩, rfl⟩)
  -- Closedness of the closure passes to the prescribed graph-norm limit.
  have hvlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f
    (fun n => (hf n).1) g hg).mpr hc
  have hdlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D
    (fun n => (hf n).2.1) Dg hDg).mpr hDc
  have hlim : (hg.toLp g, hDg.toLp Dg) ∈ closure S :=
    isClosed_closure.mem_of_tendsto (hvlim.prodMk_nhds hdlim)
      (Eventually.of_forall hmem)
  -- Sequential closure supplies a single sequence of cylindrical approximants.
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hlim
  choose C hC using hu
  have hut' : Tendsto (fun n => pair (C n)) atTop (𝓝 (hg.toLp g, hDg.toLp Dg)) := by
    simpa only [hC] using hut
  refine ⟨hg, hDg, fun n => (C n).val, fun n => (C n).property, ?_, ?_⟩
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => (C n).val.value W) (fun n => (C n).property.1) g hg).mp
        ((continuous_fst.tendsto (hg.toLp g, hDg.toLp Dg)).comp hut')
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => (C n).val.gradient W) (fun n => (C n).property.2) Dg hDg).mp
        ((continuous_snd.tendsto (hg.toLp g, hDg.toLp Dg)).comp hut')

end GaussianAnalysis.GaussianSobolev

namespace GaussianAnalysis.OneJumpLocalization







/-- Continuity and deterministic loading bounds; pinned ZH-E6 §7.3, (12), (18). -/
theorem loading_bounds_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (x : ℝ) :
    Continuous (energyTest φ ε x 0) ∧ Continuous (spatialTest φ ε x) ∧
    (∀ t : ℝ, 0 ≤ t → ‖energyTest φ ε x 0 t‖ ^ 2 ≤ |x| + 2 * t) ∧
    (∀ t : ℝ, spatialTest φ ε x t ≠ 0 ∧
      ‖spatialTest φ ε x t‖ ≤ Real.sqrt 5 * ‖φ.slopeTest ε 0‖) := by
  have hp := φ.intervalTest_properties_provider ε
  -- Spatial translation is continuous in L², including both noise components.
  have hsingle (i : Fin 2) : Continuous (fun a : Lp ℝ 2 (volume : Measure ℝ) =>
      (PiLp.single 2 i a : Noise)) :=
    (Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2
      (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure ℝ)) i a b).continuous
  have hI : Continuous (fun t => φ.intervalTest ε (x + t)) :=
    hp.1.continuous.comp (continuous_const.add continuous_id)
  have hS : Continuous (fun t => φ.slopeTest ε (x + t)) :=
    (φ.contDiff_slopeTest ε).continuous.comp (continuous_const.add continuous_id)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Continuous (fun t => PiLp.single 2 0
        (φ.intervalTest ε (x + t) - φ.intervalTest ε x) +
        PiLp.single 2 1 (φ.intervalTest ε (x + t)) : ℝ → Noise)
    exact ((hsingle 0).comp (hI.sub continuous_const)).add ((hsingle 1).comp hI)
  · exact ((hsingle 0).comp (hS.sub continuous_const)).add ((hsingle 1).comp hS)
  · intro t ht
    -- Orthogonality and the interval contraction give (12).
    have hincr := interval_increment_norm_sq φ ε x t
    have hx := hp.2.2.1 (x + t)
    have ha : |x + t| ≤ |x| + t := by simpa only [abs_of_nonneg ht] using abs_add_le x t
    simp only [energyTest, ite_true, two_component_norm_sq]
    rw [abs_of_nonneg ht] at hincr
    linarith only [hincr, hx, ha]
  · intro t
    have hnorm (u : ℝ) : ‖φ.slopeTest ε u‖ = ‖φ.slopeTest ε 0‖ := by
      nlinarith only [hp.2.2.2 u, hp.2.2.2 0, norm_nonneg (φ.slopeTest ε u),
        norm_nonneg (φ.slopeTest ε 0)]
    have hne : φ.slopeTest ε (x + t) ≠ 0 := by
      intro hz
      have hpos := (φ.covariance_properties_provider ε).2.2.2.2.2.2
      have hn := hp.2.2.2 (x + t)
      rw [hz, norm_zero, zero_pow two_ne_zero] at hn
      exact hpos.ne' hn.symm
    refine ⟨?_, ?_⟩
    · intro hz
      apply hne
      have hh := congrArg (fun v : Noise => v 1) hz
      simpa only [spatialTest, PiLp.add_apply, PiLp.single_eq_same,
        PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0), zero_add, PiLp.zero_apply] using hh
    · -- The first component costs at most twice the common slope norm.
      have hd := norm_sub_le (φ.slopeTest ε (x + t)) (φ.slopeTest ε x)
      rw [hnorm (x + t), hnorm x] at hd
      have heq : ‖spatialTest φ ε x t‖ ^ 2 =
          ‖φ.slopeTest ε (x + t) - φ.slopeTest ε x‖ ^ 2 + ‖φ.slopeTest ε 0‖ ^ 2 := by
        rw [spatialTest, two_component_norm_sq, hnorm (x + t)]
      have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have hdsq : ‖φ.slopeTest ε (x + t) - φ.slopeTest ε x‖ ^ 2 ≤
          (2 * ‖φ.slopeTest ε 0‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (by linarith only [hd])
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [heq, mul_pow, hsqrt]
      nlinarith only [hdsq]

/-- Convolution pairing, with the terminal degeneration explicit;
pinned ZH-E6 §7.7, (24). -/
theorem pairing_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (x y s t : ℝ) (k : Fin 2)
    (hs : k = 1 → s = 0) :
    inner ℝ (energyTest φ ε y k s) (spatialTest φ ε x t) =
      (if k = 0 then psi φ ε (y + s - x - t) - psi φ ε (y - x - t) -
        psi φ ε (y + s - x) + psi φ ε (y - x) else 0) +
      psi φ ε (y + s - x - t) + psi φ ε (x + t) := by
  -- Identify each component pairing with the printed primitive convolution.
  have hp (a w : ℝ) : inner ℝ (φ.intervalTest ε a) (φ.slopeTest ε w) =
      psi φ ε (a - w) + psi φ ε w := by
    rw [real_inner_comm, psi_eq_covariancePrimitive_provider]
    exact ((φ.slope_interval_contraction_provider ε w a).2.2.1).trans (add_comm _ _)
  by_cases hk : k = 0
  · -- The level-zero loading pairs componentwise, producing four differences.
    simp only [energyTest, ite_eq_left hk, spatialTest, two_component_inner,
      inner_sub_left, inner_sub_right]
    simp only [hp, sub_add_eq_sub_sub]
    ring
  · -- At terminal level the interval length is zero by the stated premise.
    have hk1 : k = 1 := by omega
    have hs0 := hs hk1
    subst s
    have heq := two_component_inner
      (0 : Lp ℝ 2 (volume : Measure ℝ)) (φ.intervalTest ε y)
      (φ.slopeTest ε (x + t) - φ.slopeTest ε x) (φ.slopeTest ε (x + t))
    have hz : (PiLp.single 2 (0 : Fin 2)
        (0 : Lp ℝ 2 (volume : Measure ℝ)) : Noise) = 0 :=
      (PiLp.single_eq_zero_iff 2 0).2 rfl
    simp only [hz, zero_add, inner_zero_left] at heq
    simp only [energyTest, ite_eq_right hk, spatialTest, heq, hp,
      add_zero, zero_add, sub_add_eq_sub_sub]





/-- Scalar Gaussian IBP under the section growth bound, including its absolute
integrability conclusions; pinned ZH-E6 §7.6, (19). -/
theorem scalar_ibp_of_growth_provider (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ C A : ℝ, ∀ r, |f r| + |deriv f r| ≤ C * (1 + |r|) * Real.exp (A * |r|)) :
    Integrable f (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (deriv f) (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (fun r => r * f r) (ProbabilityTheory.gaussianReal 0 1) ∧
    (∫ r, r * f r ∂ProbabilityTheory.gaussianReal 0 1) =
      ∫ r, deriv f r ∂ProbabilityTheory.gaussianReal 0 1 := by
  -- The growth estimate supplies the absolute integrability hypotheses.
  obtain ⟨hfi, hdi, hpi⟩ := scalar_growth_integrable f hf hb
  -- Reuse the scalar cutoff-removal identity on that domain.
  exact ⟨hfi, hdi, hpi,
    (integral_deriv_gaussianReal_standard_of_integrable_provider f hf hpi hdi).2.2⟩



/-- Reconstruction is jointly continuous, hence measurable, including spatial
evaluation; pinned ZH-E6 §7.6, measurable scalar representatives in (19). -/
theorem reconstruct_continuous_provider (d : Fin 2 → C(ℝ, ℝ)) :
    Continuous (fun z : ℝ × (Fin 2 → C(ℝ, ℝ)) => reconstruct d z.1 z.2) ∧
    Continuous (fun z : (ℝ × (Fin 2 → C(ℝ, ℝ))) × ℝ =>
      fun i => reconstruct d z.1.1 z.1.2 i z.2) := by
  -- Addition and scalar multiplication are continuous on continuous-path space.
  have hc : Continuous (fun z : ℝ × (Fin 2 → C(ℝ, ℝ)) => reconstruct d z.1 z.2) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_snd).add
      (continuous_fst.smul continuous_const)
  -- Evaluation on the locally compact spatial domain is jointly continuous.
  refine ⟨hc, continuous_pi fun i => ?_⟩
  exact Continuous.eval
    (((continuous_apply i).comp hc).comp continuous_fst) continuous_snd



end GaussianAnalysis.OneJumpLocalization
