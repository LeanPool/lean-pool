/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.TwoSidedGaussian
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.Defs
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.LinearIsometry
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Isonormal.BrownianIntervalsAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Brownian interval tests and completed sigma-algebras

Brownian interval increments extend to a centered isonormal process on spatial L².
The extension is measurable in the completed Brownian sigma-algebra and preserves
independence from auxiliary random elements; [BI-2.1] and [BI-3.1].
-/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

private lemma interval_indicator_eq_sub (a b : ℝ) (hab : a ≤ b) :
    indicatorConstLp 2 (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))
      measure_Ioc_lt_top.ne (1 : ℝ) = orientedIntervalTest b - orientedIntervalTest a := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Ioc (a := a) (b := b)) (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ)),
    Lp.coeFn_sub (orientedIntervalTest b) (orientedIntervalTest a),
    (orientedInterval_memLp b).coeFn_toLp, (orientedInterval_memLp a).coeFn_toLp]
    with x hi hsub hb ha
  rw [hi, hsub, Pi.sub_apply]
  change _ = ((orientedInterval_memLp b).toLp (orientedInterval b) : ℝ → ℝ) x -
    ((orientedInterval_memLp a).toLp (orientedInterval a) : ℝ → ℝ) x
  rw [hb, ha]
  simp only [orientedInterval, Pi.sub_apply, Set.indicator_apply, Set.mem_Ioc]
  split_ifs <;> simp_all <;> linarith

/-- Oriented interval indicators have dense real linear span in spatial `L²`.
This gives the domain of the Brownian increment extension in [BI-2.1]. -/
theorem dense_span_orientedIntervalTest_provider :
    Dense (Submodule.span ℝ (Set.range orientedIntervalTest) :
      Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  -- Differences of pinned intervals give every bounded interval indicator.
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply eq_top_of_interval_indicator_mem _ (Submodule.isClosed_topologicalClosure _)
  intro a b
  by_cases hab : a ≤ b
  · rw [interval_indicator_eq_sub a b hab]
    apply Submodule.sub_mem
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, rfl⟩)
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, rfl⟩)
  · have he : Ioc a b = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hab)
    have hz : indicatorConstLp 2 (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := a) (b := b))
        measure_Ioc_lt_top.ne (1 : ℝ) = 0 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
        (hs := measurableSet_Ioc (a := a) (b := b))
        (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with x hx
      simp [he] at hx ⊢
    rw [hz]
    exact Submodule.zero_mem _

/-- Agreement on the oriented interval tests determines a continuous linear
isometry on all spatial `L²`; the uniqueness step in [BI-2.1]. -/
theorem linearIsometry_eq_of_orientedIntervalTest_eq_provider
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T U : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] E)
    (h : ∀ y, T (orientedIntervalTest y) = U (orientedIntervalTest y)) :
    T = U := by
  -- Continuity extends equality from the dense linear span of interval tests.
  have heq : T.toContinuousLinearMap = U.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on dense_span_orientedIntervalTest_provider
      (by rintro _ ⟨y, rfl⟩; exact h y)
  exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun heq x)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite families of two-sided Brownian interval increments are jointly
centered Gaussian. Their covariance is the spatial `L²` inner product of
the oriented interval tests, including intervals that cross zero and either
endpoint order; the step-function construction in [BI-2.1]. -/
theorem finite_brownian_interval_laws_provider
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (b i) - B ω (a i)) P ∧
    (∀ i, Integrable (fun ω => B ω (b i) - B ω (a i)) P ∧
      (∫ ω, B ω (b i) - B ω (a i) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun ω =>
        (B ω (b i) - B ω (a i)) * (B ω (b j) - B ω (a j))) P ∧
      (∫ ω, (B ω (b i) - B ω (a i)) *
        (B ω (b j) - B ω (a j)) ∂P) =
        inner ℝ (orientedIntervalTest (b i) - orientedIntervalTest (a i))
          (orientedIntervalTest (b j) - orientedIntervalTest (a j)) := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  have : IsProbabilityMeasure P := hpos.isGaussianProcess.isProbabilityMeasure
  have hm := memLp_twoSided_eval P B hpos hneg
  have hmean (i : ι) : (∫ ω, B ω (b i) - B ω (a i) ∂P) = 0 := by
    rw [integral_sub ((hm (b i)).integrable (by norm_num))
      ((hm (a i)).integrable (by norm_num)),
      (integrable_twoSided_eval_and_mean P B hpos hneg (b i)).2,
      (integrable_twoSided_eval_and_mean P B hpos hneg (a i)).2, sub_self]
  refine ⟨?_, fun i => ⟨((hm (b i)).sub (hm (a i))).integrable (by norm_num), hmean i⟩, ?_⟩
  · -- Independent Brownian half-lines give joint Gaussianity at all endpoints.
    have hg := hasGaussianLaw_twoSided_evals P B hpos hneg hindep (Sum.elim a b)
    let L : (ι ⊕ ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj (Sum.inr i) : (ι ⊕ ι → ℝ) →L[ℝ] ℝ) -
        ContinuousLinearMap.proj (Sum.inl i)
    exact hg.map L
  · intro i j
    refine ⟨((hm (b i)).sub (hm (a i))).integrable_mul
      ((hm (b j)).sub (hm (a j))), ?_⟩
    -- Bilinearity transfers evaluation covariances to arbitrary oriented increments.
    have hc := covariance_fun_sub_fun_sub (hm (b i)) (hm (a i)) (hm (b j)) (hm (a j))
    have he := covariance_eq_sub ((hm (b i)).sub (hm (a i)))
      ((hm (b j)).sub (hm (a j)))
    simp only [Pi.sub_apply, Pi.mul_apply] at he
    change cov[(fun ω => B ω (b i)) - (fun ω => B ω (a i)),
      (fun ω => B ω (b j)) - (fun ω => B ω (a j)); P] = _ at hc
    rw [he, hmean i, hmean j, zero_mul, sub_zero] at hc
    rw [hc]
    simp only [covariance_twoSided_eval P B hpos hneg hindep,
      inner_sub_left, inner_sub_right]
    ring

private lemma brownian_span_properties
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    (T : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hT : ∀ y, (T (orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => B ω y)
    (c : ℝ →₀ ℝ) :
    HasGaussianLaw (T (Finsupp.linearCombination ℝ orientedIntervalTest c) : Ω → ℝ) P ∧
    (Integrable (T (Finsupp.linearCombination ℝ orientedIntervalTest c) : Ω → ℝ) P ∧
      (∫ ω, (T (Finsupp.linearCombination ℝ orientedIntervalTest c) : Ω → ℝ) ω ∂P) = 0) ∧
    Measurable[eventuallyMeasurableSpace (MeasurableSpace.comap B inferInstance) (ae P)]
      (T (Finsupp.linearCombination ℝ orientedIntervalTest c) : Ω → ℝ) := by
  classical
  have : IsProbabilityMeasure P := hpos.isGaussianProcess.isProbabilityMeasure
  -- A finite span element agrees almost surely with the same sum of path evaluations.
  have heq : (T (Finsupp.linearCombination ℝ orientedIntervalTest c) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ y ∈ c.support, c y * B ω y := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    have hall : ∀ᵐ ω ∂P, ∀ y : c.support,
        ((c y • T (orientedIntervalTest y) : Lp ℝ 2 P) : Ω → ℝ) ω = c y * B ω y :=
      ae_all_iff.mpr fun y => (Lp.coeFn_smul (c y) (T (orientedIntervalTest y))).trans
        ((hT y).const_smul (c y))
    filter_upwards [Lp.coeFn_fun_finsetSum c.support
      (fun y => c y • T (orientedIntervalTest y)), hall] with ω hsum hω
    rw [hsum]
    exact Finset.sum_congr rfl (fun y hy => hω ⟨y, hy⟩)
  -- The shared half-line Gaussian vector remains Gaussian under this finite sum.
  have hg : HasGaussianLaw (fun ω => ∑ y ∈ c.support, c y * B ω y) P := by
    have hvec := hasGaussianLaw_twoSided_evals P B hpos hneg hindep (fun y : c.support => (y : ℝ))
    let L : (c.support → ℝ) →L[ℝ] ℝ :=
      ∑ y : c.support, c y • ContinuousLinearMap.proj y
    convert hvec.map_fun L using 1
    funext ω
    simp only [L, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact (Finset.sum_coe_sort c.support (fun y => c y * B ω y)).symm
  refine ⟨hg.congr heq.symm,
    ⟨(Lp.memLp (T (Finsupp.linearCombination ℝ orientedIntervalTest c))).integrable
      (by norm_num), ?_⟩, ?_⟩
  · -- Centering passes term by term through the integrable sum.
    rw [integral_congr_ae heq, integral_finsetSum c.support
      (fun y _ => ((memLp_twoSided_eval P B hpos hneg y).integrable (by norm_num)).const_mul (c y))]
    simp only [integral_const_mul, integrable_twoSided_eval_and_mean P B hpos hneg, mul_zero,
      Finset.sum_const_zero]
  · -- Completed measurability follows from the path-evaluation representative.
    have hmeas : Measurable[MeasurableSpace.comap B inferInstance]
        (fun ω => ∑ y ∈ c.support, c y * B ω y) := by
      apply Finset.measurable_sum
      intro y _
      exact measurable_const.mul ((ContinuousMap.measurable_eval y).comp
        (comap_measurable B))
    exact hmeas.eventuallyMeasurable_of_eventuallyEq heq

/-- Brownian interval increments extend uniquely to a real linear isometry
from spatial `L²` into `L²(P)`. Its representatives form a centered isonormal
process and are measurable in the completed Brownian sigma-algebra.
The same isometry recovers every fixed pinned evaluation and every fixed
interval increment; used in [BI-2.1] and for the coupling in [BI-3.1]. -/
theorem exists_brownian_interval_linearIsometry_provider
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P) :
    ∃! T : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ a b : ℝ,
        (T (orientedIntervalTest b - orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
          fun ω => B ω b - B ω a) ∧
      (∀ y : ℝ, (T (orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
        fun ω => B ω y) ∧
      IsIsonormalProcess P (fun f => (T f : Ω → ℝ)) ∧
      Measurable[eventuallyMeasurableSpace
        (MeasurableSpace.comap B inferInstance) (ae P)]
        (fun ω f => (T f : Ω → ℝ) ω) := by
  classical
  have : IsProbabilityMeasure P := hpos.isGaussianProcess.isProbabilityMeasure
  let v (y : ℝ) : Lp ℝ 2 P :=
    (memLp_twoSided_eval P B hpos hneg y).toLp (fun ω => B ω y)
  have hv (y : ℝ) : (v y : Ω → ℝ) =ᵐ[P] fun ω => B ω y :=
    (memLp_twoSided_eval P B hpos hneg y).coeFn_toLp
  -- Evaluation covariances identify the interval map as an isometry on the span.
  have hi (x y : ℝ) : inner ℝ (v x) (v y) =
      inner ℝ (orientedIntervalTest x) (orientedIntervalTest y) := by
    have he : inner ℝ (v x) (v y) = ∫ ω, B ω x * B ω y ∂P := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv x, hv y] with ω hx hy
      simp [hx, hy, RCLike.inner_apply, mul_comm]
    rw [he]
    have hc := covariance_eq_sub (memLp_twoSided_eval P B hpos hneg x)
      (memLp_twoSided_eval P B hpos hneg y)
    rw [(integrable_twoSided_eval_and_mean P B hpos hneg x).2, (integrable_twoSided_eval_and_mean P
      B hpos hneg y).2,
      zero_mul, sub_zero] at hc
    exact hc.symm.trans (covariance_twoSided_eval P B hpos hneg hindep x y)
  obtain ⟨T, hT⟩ := exists_linearIsometry_of_inner_dense_span orientedIntervalTest v
    dense_span_orientedIntervalTest_provider hi
  have hpoint (y : ℝ) : (T (orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => B ω y := by rw [hT]; exact hv y
  -- Approximate every spatial L² test by interval step functions.
  have hall (f : Lp ℝ 2 (volume : Measure ℝ)) :
      HasGaussianLaw (T f : Ω → ℝ) P ∧
      (Integrable (T f : Ω → ℝ) P ∧ (∫ ω, (T f : Ω → ℝ) ω ∂P) = 0) ∧
      Measurable[eventuallyMeasurableSpace (MeasurableSpace.comap B inferInstance) (ae P)]
        (T f : Ω → ℝ) := by
    obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp
      (dense_span_orientedIntervalTest_provider f)
    choose c hc using fun n => Finsupp.mem_span_range_iff_exists_finsupp.mp (hxs n)
    have hp (n : ℕ) : HasGaussianLaw (T (xs n) : Ω → ℝ) P ∧
        (Integrable (T (xs n) : Ω → ℝ) P ∧ (∫ ω, (T (xs n) : Ω → ℝ) ω ∂P) = 0) ∧
        Measurable[eventuallyMeasurableSpace (MeasurableSpace.comap B inferInstance) (ae P)]
          (T (xs n) : Ω → ℝ) := by
      have h := brownian_span_properties P B hpos hneg hindep T hpoint (c n)
      simpa only [Finsupp.linearCombination_apply, hc n] using h
    exact gaussian_mean_measurable_of_tendsto_L2 P (MeasurableSpace.comap B inferInstance)
      (fun n => T (xs n)) (T f) (fun n => (hp n).1) (fun n => (hp n).2.1)
      (fun n => (hp n).2.2) ((T.continuous.tendsto f).comp hlim)
  have hinc (a b : ℝ) :
      (T (orientedIntervalTest b - orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
        fun ω => B ω b - B ω a := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (T (orientedIntervalTest b)) (T (orientedIntervalTest a)),
      hpoint b, hpoint a] with ω hsub hb ha
    rw [hsub, Pi.sub_apply, hb, ha]
  -- Scalar Gaussianity gives finite Gaussian laws; the isometry supplies covariance.
  have hiso : IsIsonormalProcess P (fun f => (T f : Ω → ℝ)) :=
    isIsonormalProcess_of_linearIsometry P T
      (fun f => (hall f).2.1)
      (gaussian_process_of_L2_scalars P T (fun f => (hall f).1))
  refine ⟨T, ⟨hinc, hpoint, hiso, ?_⟩, ?_⟩
  · let : MeasurableSpace Ω := eventuallyMeasurableSpace
      (MeasurableSpace.comap B inferInstance) (ae P)
    apply measurable_pi_iff.mpr
    exact fun f => (hall f).2.2
  · intro U hU
    apply linearIsometry_eq_of_orientedIntervalTest_eq_provider U T
    intro y
    apply Lp.ext
    exact (hU.2.1 y).trans (hpoint y).symm

/-- A random element measurable in the completed sigma-algebra of `Y`
remains independent of any random element independent of `Y`.
This standard completion property preserves the independence in [BI-2.1]
and [BI-3.1], including independence of the full isonormal family. -/
theorem indepFun_of_measurable_completed_comap_provider
    {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (P : Measure Ω) (Y : Ω → E) (X : Ω → F) (Z : Ω → G)
    (hYX : IndepFun Y X P)
    (hZ : Measurable[eventuallyMeasurableSpace
      (MeasurableSpace.comap Y inferInstance) (ae P)] Z) :
    IndepFun Z X P := by
  -- A completed Brownian event agrees almost surely with an event of Y.
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  obtain ⟨u, hu, heq⟩ := hZ hs
  obtain ⟨v, hv, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
  -- Null changes preserve both the event probability and its intersection with X.
  have hinter : (Z ⁻¹' s ∩ X ⁻¹' t) =ᵐ[P] (Y ⁻¹' v ∩ X ⁻¹' t) :=
    heq.inter (by rfl)
  rw [measure_congr hinter, measure_congr heq]
  exact hYX.measure_inter_preimage_eq_mul v t hv ht


/-- The Brownian increment construction can be performed on the original
probability space, preserving independence from an arbitrary auxiliary
random element `X`. The full isonormal family has the product sigma-algebra;
the interval equalities hold separately for each fixed pair of endpoints.
Used with the forcing family as `X` in [BI-2.1] and [BI-3.1]. -/
theorem exists_brownian_interval_isonormal_indep_provider
    {E : Type*} [MeasurableSpace E]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (X : Ω → E)
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    (hBX : IndepFun B X P) :
    ∃ T : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ a b : ℝ,
        (T (orientedIntervalTest b - orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
          fun ω => B ω b - B ω a) ∧
      (∀ y : ℝ, (T (orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
        fun ω => B ω y) ∧
      IsIsonormalProcess P (fun f => (T f : Ω → ℝ)) ∧
      Measurable[eventuallyMeasurableSpace
        (MeasurableSpace.comap B inferInstance) (ae P)]
        (fun ω f => (T f : Ω → ℝ) ω) ∧
      IndepFun (fun ω f => (T f : Ω → ℝ) ω) X P := by
  -- Construct the interval isometry on the original probability space.
  obtain ⟨T, hT, _⟩ := exists_brownian_interval_linearIsometry_provider P B hpos hneg hindep
  -- Completed Brownian measurability preserves independence of the whole family.
  exact ⟨T, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2,
    indepFun_of_measurable_completed_comap_provider P B X
      (fun ω f => (T f : Ω → ℝ) ω) hBX hT.2.2.2⟩


end GaussianAnalysis

end

end
