/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.TwoSidedBrownianCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.OrientedIntervalIndicator
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P2TwoSided.ReanchorPath

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.BrownianIntervals
public import Mathlib.Probability.IdentDistrib

/-!
# Pinned two-sided Brownian paths

Standard two-sided Brownian laws and deterministic reanchoring,
for the uses in [BI-2.1], [BI-2.2], [BI-7.1], and [BI-7.2].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace PathLaws

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

variable {P : Measure Ω} {Q : Measure Ω'}
variable {B : Ω → C(ℝ, ℝ)} {B' : Ω' → C(ℝ, ℝ)}

private lemma hasLaw_eval (hB : IsTwoSidedBrownianReal B P) (x : ℝ) :
    HasLaw (fun ω => B ω x) (gaussianReal 0 ⟨|x|, abs_nonneg x⟩) P := by
  rcases le_total 0 x with hx | hx
  · have h := hB.1.hasLaw_eval ⟨x, hx⟩
    change HasLaw (fun ω => B ω x) (gaussianReal 0 ⟨x, hx⟩) P at h
    simpa only [abs_of_nonneg hx] using h
  · have h := hB.2.1.hasLaw_eval ⟨-x, neg_nonneg.mpr hx⟩
    change HasLaw (fun ω => B ω (- -x)) (gaussianReal 0 ⟨-x, neg_nonneg.mpr hx⟩) P at h
    simpa only [neg_neg, abs_of_nonpos hx] using h

/-- Every finite subfamily of a Gaussian process is Gaussian, allowing
repeated indices; the finite-mesh input in [BI-7.1] and H `thm:ocy`. -/
theorem has_gaussian_law_finite_family
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {ι : Type*} [Finite ι] (t : ι → T) :
    HasGaussianLaw (fun ω i => X (t i) ω) P := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  let L : ((Finset.univ.image t) → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun f i := f ⟨t i, by simp⟩
      map_add' f g := by ext; rfl
      map_smul' c f := by ext; rfl }
  exact (hX.hasGaussianLaw _).map L

private lemma gaussian_evals (hB : IsTwoSidedBrownianReal B P)
    {ι : Type*} [Finite ι] (x : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (x i)) P :=
  GaussianAnalysis.hasGaussianLaw_twoSided_evals P B hB.1 hB.2.1 hB.2.2 x

private lemma integral_eval_zero (hB : IsTwoSidedBrownianReal B P) (x : ℝ) :
    (∫ ω, B ω x ∂P) = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  exact (hasLaw_eval hB x).integral_eq.trans (integral_id_gaussianReal (μ := 0))

private lemma covariance_eval (hB : IsTwoSidedBrownianReal B P) (x y : ℝ) :
    cov[fun ω => B ω x, fun ω => B ω y; P] = twoSidedBrownianCovariance x y := by
  -- Use the same independent half-line construction as the interval isometry.
  exact (GaussianAnalysis.covariance_twoSided_eval P B hB.1 hB.2.1 hB.2.2 x y).trans
    (GaussianAnalysis.orientedIntervalTest_properties_provider x y).2.2

/-- Every finite family of evaluations is jointly centered Gaussian with the
two-sided Brownian covariance, including repeated points and both half-lines;
[BI-2.1] and [BI-7.1]. -/
theorem IsTwoSidedBrownianReal.finite_dimensional_laws_provider
    (hB : IsTwoSidedBrownianReal B P)
    {ι : Type*} [Finite ι] (x : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (x i)) P ∧
      (∀ i, Integrable (fun ω => B ω (x i)) P ∧
        (∫ ω, B ω (x i) ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => B ω (x i) * B ω (x j)) P ∧
        (∫ ω, B ω (x i) * B ω (x j) ∂P) =
          twoSidedBrownianCovariance (x i) (x j) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hg := gaussian_evals hB x
  have := hB.1.isGaussianProcess.isProbabilityMeasure
  refine ⟨hg, fun i => ⟨(hg.eval i).integrable, integral_eval_zero hB _⟩, fun i j => ?_⟩
  have hi := (hg.eval i).memLp_two
  have hj := (hg.eval j).memLp_two
  refine ⟨hi.integrable_mul hj, ?_⟩
  have hc := covariance_eval hB (x i) (x j)
  rw [covariance_eq_sub hi hj, integral_eval_zero hB, integral_eval_zero hB,
    zero_mul, sub_zero] at hc
  exact hc

/-- A two-sided Brownian path is an almost everywhere measurable continuous-path
random element and is pinned at zero almost surely; [BI-2.1]–[BI-2.2]. -/
theorem IsTwoSidedBrownianReal.aemeasurable_and_zero_provider
    (hB : IsTwoSidedBrownianReal B P) :
    AEMeasurable B P ∧ (∀ᵐ ω ∂P, B ω 0 = 0) := by
  -- Countable dense observations determine the continuous path.
  exact ⟨aemeasurable_continuousMap_of_eval fun x => (hasLaw_eval hB x).aemeasurable,
    hB.1.eval_zero_ae_eq_zero⟩

private lemma covariance_nonneg (s t : ℝ≥0) :
    twoSidedBrownianCovariance s t = min (s : ℝ) t := by
  rw [twoSidedBrownianCovariance, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg]
  rcases le_total s t with h | h
  · rw [min_eq_left (NNReal.coe_le_coe.mpr h), abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr
    h))]; ring
  · rw [min_eq_right (NNReal.coe_le_coe.mpr h), abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
    h))]; ring

private lemma covariance_neg (x y : ℝ) :
    twoSidedBrownianCovariance (-x) (-y) = twoSidedBrownianCovariance x y := by
  simp only [twoSidedBrownianCovariance, abs_neg, neg_sub_neg, abs_sub_comm]

/-- A continuous-path process is standard two-sided Brownian exactly when its
finite laws are centered Gaussian with the Brownian covariance.
This identifies the pinned-height limit in [BI-7.1]. -/
theorem isTwoSidedBrownianReal_iff_gaussian_provider :
    IsTwoSidedBrownianReal B P ↔
      IsGaussianProcess (fun x ω => B ω x) P ∧
        (∀ x, Integrable (fun ω => B ω x) P ∧
          (∫ ω, B ω x ∂P) = 0) ∧
        ∀ x y,
          Integrable (fun ω => B ω x * B ω y) P ∧
          (∫ ω, B ω x * B ω y ∂P) =
            twoSidedBrownianCovariance x y := by
  constructor
  · intro hB
    have hg : IsGaussianProcess (fun x ω => B ω x) P :=
      ⟨fun I => gaussian_evals hB (fun i : I => i.1)⟩
    refine ⟨hg, fun x => ⟨(hg.hasGaussianLaw_eval x).integrable, integral_eval_zero hB x⟩, ?_⟩
    intro x y
    exact (hB.finite_dimensional_laws_provider (fun i : Bool => if i then x else y)).2.2 true false
  · rintro ⟨hg, hm, hc⟩
    have := hg.isProbabilityMeasure
    -- The given second moments are covariances because the means vanish.
    have hcov (x y : ℝ) : cov[fun ω => B ω x, fun ω => B ω y; P] =
        twoSidedBrownianCovariance x y := by
      rw [covariance_eq_sub (hg.hasGaussianLaw_eval x).memLp_two
        (hg.hasGaussianLaw_eval y).memLp_two, (hm x).2, (hm y).2, zero_mul, sub_zero]
      exact (hc x y).2
    have hp := hg.comp_right (fun t : ℝ≥0 => (t : ℝ))
    have hn := hg.comp_right (fun t : ℝ≥0 => -(t : ℝ))
    have hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P :=
      { toIsPreBrownianReal := hp.isPreBrownianReal_of_covariance
          (fun t => (hm t).2) (fun s t hst => by
            change cov[fun ω => B ω (s : ℝ), fun ω => B ω (t : ℝ); P] = (s : ℝ)
            rw [hcov, covariance_nonneg, min_eq_left (NNReal.coe_le_coe.mpr hst)])
        cont := Filter.Eventually.of_forall fun ω => (B ω).continuous.comp NNReal.continuous_coe }
    have hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P :=
      { toIsPreBrownianReal := hn.isPreBrownianReal_of_covariance
          (fun t => (hm (-t)).2) (fun s t hst => by
            change cov[fun ω => B ω (-(s : ℝ)), fun ω => B ω (-(t : ℝ)); P] = (s : ℝ)
            rw [hcov, covariance_neg, covariance_nonneg, min_eq_left (NNReal.coe_le_coe.mpr hst)])
        cont := Filter.Eventually.of_forall fun ω =>
          (B ω).continuous.comp NNReal.continuous_coe.neg }
    -- Opposite half-lines have zero covariance and hence are independent.
    have hj := hg.comp_right (Sum.elim (fun t : ℝ≥0 => (t : ℝ)) (fun t : ℝ≥0 => -(t : ℝ)))
    have hj' : IsGaussianProcess (Sum.elim (fun t : ℝ≥0 => fun ω => B ω (t : ℝ))
        (fun t : ℝ≥0 => fun ω => B ω (-(t : ℝ)))) P := by
      convert hj using 1
      funext t
      cases t <;> rfl
    have hi := hj'.indepFun_of_covariance_eq_zero hp.aemeasurable hn.aemeasurable
      (fun s t => by
        rw [hcov, twoSidedBrownianCovariance, abs_of_nonneg s.coe_nonneg,
          abs_neg, abs_of_nonneg t.coe_nonneg,
          abs_of_nonneg (sub_nonneg.mpr ((neg_nonpos.mpr t.coe_nonneg).trans s.coe_nonneg))]
        ring)
    exact ⟨hpos, hneg, hi⟩

private lemma finite_map_eq (hB : IsTwoSidedBrownianReal B P)
    (hB' : IsTwoSidedBrownianReal B' Q) {ι : Type*} [Finite ι] (x : ι → ℝ) :
    P.map (fun ω i => B ω (x i)) = Q.map (fun ω i => B' ω (x i)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hg := gaussian_evals hB x
  have hg' := gaussian_evals hB' x
  have := hB.1.isGaussianProcess.isProbabilityMeasure
  have := hB'.1.isGaussianProcess.isProbabilityMeasure
  -- Centered Gaussian vectors are determined by their covariance matrix.
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg'.aemeasurable]
  change P.map (fun ω => WithLp.toLp 2 (fun i => B ω (x i))) =
    Q.map (fun ω => WithLp.toLp 2 (fun i => B' ω (x i)))
  have hi := (hg.toLp_pi 2).isGaussian_map
  have hi' := (hg'.toLp_pi 2).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map (hg.toLp_pi 2).aemeasurable (by fun_prop),
      integral_map (hg'.toLp_pi 2).aemeasurable (by fun_prop)]
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).injective
    rw [← ContinuousLinearEquiv.integral_comp_comm, ← ContinuousLinearEquiv.integral_comp_comm]
    change (∫ ω, (fun i => B ω (x i)) ∂P) = (∫ ω, (fun i => B' ω (x i)) ∂Q)
    ext i
    rw [eval_integral (fun i => (hg.eval i).integrable),
      eval_integral (fun i => (hg'.eval i).integrable)]
    exact (integral_eval_zero hB _).trans (integral_eval_zero hB' _).symm
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [covarianceBilin_apply_pi (fun i => (hg.eval i).memLp_two),
      covarianceBilin_apply_pi (fun i => (hg'.eval i).memLp_two)]
    simp_rw [covariance_eval hB, covariance_eval hB']

/-- Standard two-sided Brownian continuous-path random elements have the same
compact-open Borel law, even on different probability spaces;
[BI-7.1]–[BI-7.2]. -/
theorem IsTwoSidedBrownianReal.identDistrib_provider
    (hB : IsTwoSidedBrownianReal B P)
    (hB' : IsTwoSidedBrownianReal B' Q) :
    IdentDistrib B B' P Q := by
  have hm := hB.aemeasurable_and_zero_provider.1
  have hm' := hB'.aemeasurable_and_zero_provider.1
  have := hB.1.isGaussianProcess.isProbabilityMeasure
  have := hB'.1.isGaussianProcess.isProbabilityMeasure
  -- Finite evaluations determine the compact-open path law.
  apply identDistrib_continuous_of_fin_eval hm hm'
  intro n x
  exact ⟨(gaussian_evals hB x).aemeasurable, (gaussian_evals hB' x).aemeasurable,
    finite_map_eq hB hB' x⟩

/-- Brownian evaluations have integrable exponential moments of every real
order, with variance `|x|`; used for the initial-profile moments in [BI-2.2]. -/
theorem IsTwoSidedBrownianReal.integrable_exp_mul_eval_provider
    (hB : IsTwoSidedBrownianReal B P) (p x : ℝ) :
    Integrable (fun ω => Real.exp (p * B ω x)) P ∧
      (∫ ω, Real.exp (p * B ω x) ∂P) =
        Real.exp (p ^ 2 * |x| / 2) := by
  -- Use the one-point Gaussian law on the appropriate half-line.
  have hlaw := hasLaw_eval hB x
  have hint := hlaw.integrable_comp (integrable_exp_mul_gaussianReal p)
  have hmoment := mgf_gaussianReal hlaw p
  change (∫ ω, Real.exp (p * B ω x) ∂P) = Real.exp (0 * p + |x| * p ^ 2 / 2) at hmoment
  exact ⟨hint, by simpa only [zero_mul, mul_zero, zero_add, mul_comm] using hmoment⟩

/-- Deterministic reanchoring is continuous for the compact-open topology;
used to transport the path law in [BI-7.2]. -/
theorem continuous_reanchorPath_provider (a : ℝ) :
    Continuous (reanchorPath a) := by
  -- Translation and subtraction of the new origin are continuous operations.
  let shift : C(ℝ, ℝ) := ⟨fun x => x + a, continuous_id.add continuous_const⟩
  have hshift := ContinuousMap.continuous_precomp (Z := ℝ) shift
  have horigin : Continuous (fun w : C(ℝ, ℝ) => ContinuousMap.const ℝ (w a)) :=
    ContinuousMap.continuous_const'.comp (continuous_eval_const a)
  exact hshift.sub horigin

/-- The spatial L² increment has the two-endpoint oriented indicator as its
representative, for the identical endpoints in either order; [BI-2.1]. -/
theorem orientedIntervalTest_sub_ae_eq_indicator (a b : ℝ) :
    (GaussianAnalysis.orientedIntervalTest b - GaussianAnalysis.orientedIntervalTest a :
      Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[volume] orientedIntervalIndicator a b := by
  -- Subtract the anchored representatives before identifying the interval.
  filter_upwards [Lp.coeFn_sub (GaussianAnalysis.orientedIntervalTest b)
      (GaussianAnalysis.orientedIntervalTest a),
    (GaussianAnalysis.orientedIntervalTest_properties_provider b a).1,
    (GaussianAnalysis.orientedIntervalTest_properties_provider a b).1] with z hsub hb ha
  rw [hsub, Pi.sub_apply, hb, ha]
  simp only [GaussianAnalysis.orientedInterval, orientedIntervalIndicator,
    Pi.sub_apply, Set.indicator_apply, Set.mem_Ioc]
  split_ifs <;> simp_all <;> linarith

/-- The product of two oriented indicators is integrable, and its integral is
the L² inner product of the corresponding increments at the same endpoints;
[BI-2.1] and [BI-7.1]. -/
theorem integral_orientedIntervalIndicator_mul_eq_inner (a b c d : ℝ) :
    Integrable (fun z => orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) ∧
      (∫ z, orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) =
        inner ℝ (GaussianAnalysis.orientedIntervalTest b - GaussianAnalysis.orientedIntervalTest a)
          (GaussianAnalysis.orientedIntervalTest d - GaussianAnalysis.orientedIntervalTest c) := by
  have hab := orientedIntervalTest_sub_ae_eq_indicator a b
  have hcd := orientedIntervalTest_sub_ae_eq_indicator c d
  have hi := (Lp.memLp (GaussianAnalysis.orientedIntervalTest b -
    GaussianAnalysis.orientedIntervalTest a)).integrable_mul
      (Lp.memLp (GaussianAnalysis.orientedIntervalTest d - GaussianAnalysis.orientedIntervalTest c))
  have heq : (fun z =>
      (GaussianAnalysis.orientedIntervalTest b - GaussianAnalysis.orientedIntervalTest a :
        Lp ℝ 2 (volume : Measure ℝ)) z *
      (GaussianAnalysis.orientedIntervalTest d - GaussianAnalysis.orientedIntervalTest c :
        Lp ℝ 2 (volume : Measure ℝ)) z) =ᵐ[volume]
      (fun z => orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) :=
    hab.mul hcd
  refine ⟨hi.congr heq, ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heq] with z hz
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hz.symm

private lemma anchored_indicator_product (x y : ℝ) :
    Integrable (fun z => orientedIntervalIndicator 0 x z * orientedIntervalIndicator 0 y z) ∧
    (∫ z, orientedIntervalIndicator 0 x z * orientedIntervalIndicator 0 y z) =
      twoSidedBrownianCovariance x y := by
  -- A1 supplies the anchored covariance, after the representative bridge.
  have h := integral_orientedIntervalIndicator_mul_eq_inner 0 x 0 y
  have hz : GaussianAnalysis.orientedIntervalTest 0 = 0 := by
    apply norm_eq_zero.mp
    have hnorm := (GaussianAnalysis.orientedIntervalTest_properties_provider 0 0).2.1
    simpa only [abs_zero, sq_eq_zero_iff] using hnorm
  rw [hz, sub_zero, sub_zero] at h
  exact ⟨h.1, h.2.trans (GaussianAnalysis.orientedIntervalTest_properties_provider x y).2.2⟩

private lemma oriented_indicator_sub (a b z : ℝ) :
    orientedIntervalIndicator a b z =
      orientedIntervalIndicator 0 b z - orientedIntervalIndicator 0 a z := by
  simp only [orientedIntervalIndicator, Set.indicator_apply, Set.mem_Ioc]
  split_ifs <;> simp_all <;> linarith

/-- The inner product of oriented interval indicators is the corresponding
four-term Brownian covariance; [BI-2.1] and [BI-7.1]–[BI-7.2]. -/
theorem integral_orientedIntervalIndicator_mul_provider (a b c d : ℝ) :
    Integrable (fun z => orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) ∧
      (∫ z, orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) =
        twoSidedBrownianCovariance b d - twoSidedBrownianCovariance b c -
          twoSidedBrownianCovariance a d + twoSidedBrownianCovariance a c := by
  -- Expand each oriented interval as the difference of two anchored intervals.
  have hbd := anchored_indicator_product b d
  have hbc := anchored_indicator_product b c
  have had := anchored_indicator_product a d
  have hac := anchored_indicator_product a c
  have heq : (fun z => orientedIntervalIndicator a b z * orientedIntervalIndicator c d z) =
      (fun z => orientedIntervalIndicator 0 b z * orientedIntervalIndicator 0 d z -
        orientedIntervalIndicator 0 b z * orientedIntervalIndicator 0 c z -
        orientedIntervalIndicator 0 a z * orientedIntervalIndicator 0 d z +
        orientedIntervalIndicator 0 a z * orientedIntervalIndicator 0 c z) := by
    funext z
    rw [oriented_indicator_sub a b, oriented_indicator_sub c d]
    ring
  rw [heq]
  refine ⟨((hbd.1.sub hbc.1).sub had.1).add hac.1, ?_⟩
  have h := integral_add ((hbd.1.sub hbc.1).sub had.1) hac.1
  have h' := integral_sub (hbd.1.sub hbc.1) had.1
  have h'' := integral_sub hbd.1 hbc.1
  simp only [Pi.sub_apply] at h h'
  rw [h, h', h'', hbd.2, hbc.2, had.2, hac.2]


/-- Finite families of oriented interval increments are jointly centered
Gaussian, with covariance equal to the Lebesgue inner product of their
oriented indicators; [BI-2.1], [BI-7.1], and [BI-7.2]. -/
theorem IsTwoSidedBrownianReal.finite_increment_laws_provider
    (hB : IsTwoSidedBrownianReal B P)
    {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    let X : Ω → ι → ℝ := fun ω i => B ω (b i) - B ω (a i)
    HasGaussianLaw X P ∧
      (∀ i, Integrable (fun ω => X ω i) P ∧ (∫ ω, X ω i ∂P) = 0) ∧
      ∀ i j,
        Integrable (fun ω => X ω i * X ω j) P ∧
        Integrable (fun z => orientedIntervalIndicator (a i) (b i) z *
          orientedIntervalIndicator (a j) (b j) z) ∧
        (∫ ω, X ω i * X ω j ∂P) =
          ∫ z, orientedIntervalIndicator (a i) (b i) z *
            orientedIntervalIndicator (a j) (b j) z := by
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  -- Reuse the Gaussian interval construction on these same endpoints and paths.
  have h := GaussianAnalysis.finite_brownian_interval_laws_provider P B hB.1 hB.2.1 hB.2.2 a b
  refine ⟨h.1, h.2.1, fun i j => ?_⟩
  have hind := integral_orientedIntervalIndicator_mul_eq_inner (a i) (b i) (a j) (b j)
  exact ⟨(h.2.2 i j).1, hind.1, (h.2.2 i j).2.trans hind.2.symm⟩

/-- Reanchoring at any deterministic real point preserves standard two-sided
Brownian motion and its full continuous-path law; [BI-7.2]. -/
theorem IsTwoSidedBrownianReal.reanchor_provider
    (hB : IsTwoSidedBrownianReal B P) (a : ℝ) :
    IsTwoSidedBrownianReal (fun ω => reanchorPath a (B ω)) P ∧
      IdentDistrib (fun ω => reanchorPath a (B ω)) B P P := by
  classical
  have hg := (isTwoSidedBrownianReal_iff_gaussian_provider.mp hB).1
  have := hg.isProbabilityMeasure
  -- Reanchored evaluations are linear combinations of original evaluations.
  have hr : IsGaussianProcess (fun x ω => reanchorPath a (B ω) x) P :=
    hg.of_isGaussianProcess fun x => ⟨{x + a, a},
      { toFun f := f ⟨x + a, by simp⟩ - f ⟨a, by simp⟩
        map_add' f g := by simp; ring
        map_smul' c f := by simp; ring }, fun ω => rfl⟩
  have hm (x : ℝ) : (∫ ω, reanchorPath a (B ω) x ∂P) = 0 := by
    change (∫ ω, B ω (x + a) - B ω a ∂P) = 0
    rw [integral_sub (hg.hasGaussianLaw_eval _).integrable (hg.hasGaussianLaw_eval _).integrable,
      integral_eval_zero hB, integral_eval_zero hB, sub_self]
  have hc (x y : ℝ) : cov[fun ω => reanchorPath a (B ω) x,
      fun ω => reanchorPath a (B ω) y; P] = twoSidedBrownianCovariance x y := by
    change cov[fun ω => B ω (x + a) - B ω a, fun ω => B ω (y + a) - B ω a; P] = _
    rw [covariance_fun_sub_fun_sub (hg.hasGaussianLaw_eval _).memLp_two
      (hg.hasGaussianLaw_eval _).memLp_two (hg.hasGaussianLaw_eval _).memLp_two
      (hg.hasGaussianLaw_eval _).memLp_two]
    simp_rw [covariance_eval hB, twoSidedBrownianCovariance]
    have hxy : x + a - (y + a) = x - y := by ring
    have hx : x + a - a = x := by ring
    have hy : a - (y + a) = -y := by ring
    rw [hxy, hx, hy, abs_neg, sub_self, abs_zero]
    ring
  -- The translated covariance is again the pinned Brownian covariance.
  have hR : IsTwoSidedBrownianReal (fun ω => reanchorPath a (B ω)) P := by
    apply isTwoSidedBrownianReal_iff_gaussian_provider.mpr
    refine ⟨hr, fun x => ⟨(hr.hasGaussianLaw_eval x).integrable, hm x⟩, fun x y => ?_⟩
    have hx := (hr.hasGaussianLaw_eval x).memLp_two
    have hy := (hr.hasGaussianLaw_eval y).memLp_two
    refine ⟨hx.integrable_mul hy, ?_⟩
    have h := hc x y
    rw [covariance_eq_sub hx hy, hm, hm, zero_mul, sub_zero] at h
    exact h
  exact ⟨hR, hR.identDistrib_provider hB⟩

end PathLaws

end
