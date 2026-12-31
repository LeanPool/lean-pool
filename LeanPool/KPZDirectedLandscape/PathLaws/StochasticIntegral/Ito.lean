/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito.SpatialCutoffs
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.LocalStopped
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoLocality
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Local Itô and product rules

Spatial localization, common stopping endpoints and real and complex
product rules for Brownian motion plus finite variation; [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Local Itô formula for Brownian motion plus continuous adapted finite
variation, with arbitrary deterministic covariance, including singular
covariance. One event gives every ordered pair of endpoints, and hence
also bounded stopping endpoints. Stieltjes and time integrability are
conclusions. This is [BI-3.4a], used in [BI-3.4] and [BI-4.5]. -/
theorem ito_formula_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) :
    let X := fun u ω => B u ω + A u ω
    ∃ I : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.toFun (u.val : ℝ) (X u ω) - F.toFun (s.val : ℝ) (X s ω) =
            (∑ i, (I i u ω - I i s ω)) +
            (∫ᵛ v in Set.Ioc s u, F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc s u, F.generator a v (X v ω)
              ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let X := fun u ω => B u ω + A u ω
  let H := fun i u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)
  let Fn := fun n : ℕ => F.spatialCutoff (n + 1 : ℝ) (by positivity)
  let K := fun n i u ω => (Fn n).gradient u (X u ω) (EuclideanSpace.single i 1)
  have hXm u : Measurable[ℱ u.val] (X u) := (hB.adapted u).add (hAadapted u)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω) := by
    filter_upwards [hB.continuous, hA.2.1] with ω hb ha
    exact hb.add ha
  have hHLa u : Measurable[ℱ u.val] (fun ω => F.gradient u (X u ω)) :=
    (F.continuous_gradient.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXm u)
  have hHa i u : Measurable[ℱ u.val] (H i u) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.measurable.comp (hHLa u)
  have hHc i : ∀ᵐ ω ∂P, Continuous (fun u => H i u ω) := by
    filter_upwards [hXc] with ω hc
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (F.continuous_gradient.comp (continuous_id.prodMk hc))
  -- Construct the original local integrals before choosing any spatial cutoff.
  choose I hI using fun i =>
    exists_localBrownianIntegral_of_continuous_adapted_provider hB i (H i) (hHa i) (hHc i)
  -- Each smooth spatial cutoff has uniformly bounded derivatives.
  choose C D hC hD hgrad hhess using fun n : ℕ => F.spatialCutoff_bounds (n + 1 : ℝ) (by positivity)
  have hKLa n u : Measurable[ℱ u.val] (fun ω => (Fn n).gradient u (X u ω)) :=
    ((Fn n).continuous_gradient.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXm
      u)
  have hKa n i u : Measurable[ℱ u.val] (K n i u) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.measurable.comp (hKLa n
      u)
  have hKc n i : ∀ᵐ ω ∂P, Continuous (fun u => K n i u ω) := by
    filter_upwards [hXc] with ω hc
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      ((Fn n).continuous_gradient.comp (continuous_id.prodMk hc))
  have hKb n i : ∀ᵐ ω ∂P, ∀ u, |K n i u ω| ≤ C n :=
    Filter.Eventually.of_forall (fun ω u => ((Fn n).gradient u (X u ω)).le_opNorm _ |>.trans
      (by simpa only [PiLp.norm_single, norm_one, mul_one] using hgrad n u (X u ω)))
  -- Construct bounded L² inputs once and retain their continuous versions.
  choose f J hf hJ using fun n i => exists_integral_of_bounded_continuous_adapted
    hB i (K n i) (hKa n i) (hKc n i) (C n) (hC n) (hKb n i)
  have hJformula n := (Fn n).ito_all_endpoints_bounded hB A hA hAadapted
    (C n) (D n) (hC n) (hD n) (hgrad n) (hhess n) (f n) (J n) (hf n) (hJ n)
  have hmatch n i := (hI i).pathwise_locality_bounded (hJ n i)
    (hHa i) (hKa n i) (hHc i) (hKc n i) (C n) (hC n) (hKb n i) (hf n i)
  refine ⟨I, hI, ?_⟩
  -- Whole-horizon locality is the retained route BI-DEV-3 for [BI-3.4a].
  -- Countably many cutoff formulas and consistency events suffice, since
  -- every continuous state path lies inside some cutoff ball.
  filter_upwards [ae_all_iff.2 hJformula, ae_all_iff.2 (fun n => ae_all_iff.2 (hmatch n)), hXc]
    with ω hj hm hc
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hinside u : ‖X u ω‖ < (n + 1 : ℝ) :=
    (hR u (Set.mem_univ _)).trans_lt (hn.trans (by linarith))
  have hcoef u := F.spatialCutoff_eq (n + 1 : ℝ) (by positivity) u (X u ω) (hinside u)
  have hIeq i u : J n i u ω = I i u ω := by
    apply (hm n i (fun v => ?_) u).symm
    exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (hcoef v).2.1.symm
  obtain ⟨hv, hl, hg, he⟩ := hj n
  have hL : (fun v => (Fn n).gradient v (X v ω)) = (fun v => F.gradient v (X v ω)) :=
    funext (fun v => (hcoef v).2.1)
  have hG : (fun v => (Fn n).generator a v (X v ω)) = (fun v => F.generator a v (X v ω)) :=
    funext (fun v => (hcoef v).2.2 a)
  rw [hL] at hl
  rw [hG] at hg
  refine ⟨hv, hl, hg, ?_⟩
  intro s u hsu
  have heq := he s u hsu
  simp_rw [hIeq] at heq
  rw [hL, hG, (hcoef u).1, (hcoef s).1] at heq
  exact heq

/-- The stopped form of [BI-3.4a] evaluates the same continuous local
integrals at the two stopping times. The Stieltjes and time integrals
are pathwise, with their integrability included. This supplies K7a and
the evaluations in [BI-3.4], [BI-4.1] and [BI-4.5], without P14 objects. -/
theorem ito_stopping_endpoints_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    let X := fun u ω => B u ω + A u ω
    ∃ I : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        F.toFun ((τ ω).val : ℝ) (X (τ ω) ω) -
          F.toFun ((σ ω).val : ℝ) (X (σ ω) ω) =
            (∑ i, (I i (τ ω) ω - I i (σ ω) ω)) +
            (∫ᵛ v in Set.Ioc (σ ω) (τ ω), F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc (σ ω) (τ ω), F.generator a v (X v ω)
              ∂occupationTimeMeasure T  := by
  rcases And.intro hσ hτ with ⟨_, _⟩
  obtain ⟨I, hI, he⟩ := ito_formula_provider hB A hA hAadapted F
  refine ⟨I, hI, he.mono (fun ω hω => ?_)⟩
  obtain ⟨hv, hl, hg, hformula⟩ := hω
  exact ⟨hv, hl, hg, hformula (σ ω) (τ ω) (hστ ω)⟩

/-- Product rule for two `C^{1,2}` functions of the same Brownian plus
finite-variation state. In addition to `F dG + G dF`, the time drift
contains the full covariance contraction of their gradients. The local
stochastic integrals have the product-rule integrands, and all integrals
are finite pathwise. This is the product rule of [BI-3.4a], used by P17
and P18 for the density and characteristic-function products in [BI-4.5]. -/
theorem ito_product_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (A u))
    (F G : C12Function ι T) :
    let X := fun u ω => B u ω + A u ω
    ∃ I : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.productGradient G u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.productGradient G u (X u ω)) ∧
        Integrable (fun u => F.productGenerator G a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.toFun (u.val : ℝ) (X u ω) * G.toFun (u.val : ℝ) (X u ω) -
            F.toFun (s.val : ℝ) (X s ω) * G.toFun (s.val : ℝ) (X s ω) =
              (∑ i, (I i u ω - I i s ω)) +
              (∫ᵛ v in Set.Ioc s u, F.productGradient G v (X v ω)
                ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
              ∫ v in Set.Ioc s u, F.productGenerator G a v (X v ω)
                ∂occupationTimeMeasure T  := by
  have hsym i j : a i j = a j i := hB.posSemidef.isHermitian.apply j i
  have hm := ito_formula_provider hB A hA hAadapted (F.mul G)
  simp only [C12Function.mul_gradient, C12Function.mul_generator F G a hsym] at hm
  exact hm

/-- Postcomposition of a Stieltjes differential by a continuous linear
map commutes with its integral, with integrability included. This is
the real-to-complex passage in [BI-3.4a]. -/
theorem stieltjes_integral_postcompose
    {Z E G K : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    (μ : VectorMeasure Z E) (L : Z → E →L[ℝ] G) (hL : μ.Integrable L)
    (C : G →L[ℝ] K) :
    μ.Integrable (fun v => C.comp (L v)) ∧
      (∫ᵛ v, C.comp (L v) ∂[(ContinuousLinearMap.apply ℝ K).flip; μ]) =
        C (∫ᵛ v, L v ∂[(ContinuousLinearMap.apply ℝ G).flip; μ]) := by
  let D := ContinuousLinearMap.compL ℝ E G K C
  have hcbm : (ContinuousLinearMap.apply ℝ K).flip ∘L D =
      (ContinuousLinearMap.compL ℝ E G K C) ∘L (ContinuousLinearMap.apply ℝ G).flip := by
    ext l x
    rfl
  refine ⟨D.integrable_comp hL, ?_⟩
  change (∫ᵛ v, D (L v) ∂[(ContinuousLinearMap.apply ℝ K).flip; μ]) =
    C (∫ᵛ v, L v ∂[(ContinuousLinearMap.apply ℝ G).flip; μ])
  rw [VectorMeasure.integral_continuousLinearMap_comp (C := D) hL, hcbm,
    ← VectorMeasure.continuousLinearMap_apply_integral (C := C) hL]

/-- Combining real Stieltjes differentials gives the corresponding
complex differential and its integral. No conjugation occurs; [BI-3.4a]. -/
theorem stieltjes_integral_complex
    {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : VectorMeasure Z E) (L M : Z → E →L[ℝ] ℝ)
    (hL : μ.Integrable L) (hM : μ.Integrable M) :
    μ.Integrable (fun v => Complex.ofRealCLM.comp (L v) +
      Complex.I • (Complex.ofRealCLM.comp (M v))) ∧
    ∀ s : Set Z, (∫ᵛ v in s, Complex.ofRealCLM.comp (L v) +
      Complex.I • (Complex.ofRealCLM.comp (M v)) ∂[(ContinuousLinearMap.apply ℝ ℂ).flip; μ]) =
      ((∫ᵛ v in s, L v ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; μ] : ℝ) : ℂ) +
      Complex.I * ((∫ᵛ v in s, M v ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; μ] : ℝ) : ℂ) := by
  let C : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hMcomp (v : Z) : C.comp (M v) = Complex.I • (Complex.ofRealCLM.comp (M v)) := by
    ext x
    rfl
  have hr := stieltjes_integral_postcompose μ L hL Complex.ofRealCLM
  have hi := stieltjes_integral_postcompose μ M hM C
  simp_rw [hMcomp] at hi
  refine ⟨hr.1.add hi.1, ?_⟩
  intro s
  have hr' := stieltjes_integral_postcompose (μ.restrict s) L hL.integrableOn Complex.ofRealCLM
  have hi' := stieltjes_integral_postcompose (μ.restrict s) M hM.integrableOn C
  simp_rw [hMcomp] at hi'
  rw [VectorMeasure.integral_fun_add hr'.1 hi'.1, hr'.2, hi'.2]
  rfl

/-- Complex Itô formula, obtained by applying the real formula to the
real and imaginary `C^{1,2}` components of `F`. Both local integral families
and all endpoint identities share one event. This covers the exponential
test in [BI-4.5], through P18, and the complex scope of [BI-3.4a]. -/
theorem ito_complex_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (A u))
    (F : ComplexC12Function ι T) :
    let X := fun u ω => B u ω + A u ω
    ∃ I J : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.re.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.im.gradient u (X u ω) (EuclideanSpace.single i 1)) (J i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.eval u (X u ω) - F.eval s (X s ω) =
            (∑ i, (((I i u ω - I i s ω : ℝ) : ℂ) +
              Complex.I * ((J i u ω - J i s ω : ℝ) : ℂ))) +
            (∫ᵛ v in Set.Ioc s u, F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℂ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc s u, F.generator a v (X v ω)
              ∂occupationTimeMeasure T  := by
  obtain ⟨I, hI, hre⟩ := ito_formula_provider hB A hA hAadapted F.re
  obtain ⟨J, hJ, him⟩ := ito_formula_provider hB A hA hAadapted F.im
  refine ⟨I, J, hI, hJ, ?_⟩
  filter_upwards [hre, him] with ω hr hi
  obtain ⟨hv, hLr, hgr, her⟩ := hr
  obtain ⟨hv', hLi, hgi, hei⟩ := hi
  have hevar : hv' = hv := Subsingleton.elim _ _
  subst hv'
  have hs := stieltjes_integral_complex hv.vectorMeasure
    (fun v => F.re.gradient v (B v ω + A v ω))
    (fun v => F.im.gradient v (B v ω + A v ω)) hLr hLi
  have hg : Integrable (fun v => F.generator a v (B v ω + A v ω)) (occupationTimeMeasure T) :=
    hgr.ofReal.add (hgi.ofReal.const_mul Complex.I)
  refine ⟨hv, hs.1, hg, ?_⟩
  intro s u hsu
  have htime : (∫ v in Set.Ioc s u, F.generator a v (B v ω + A v ω) ∂occupationTimeMeasure T) =
      ((∫ v in Set.Ioc s u, F.re.generator a v (B v ω + A v ω) ∂occupationTimeMeasure T : ℝ) : ℂ) +
      Complex.I * ((∫ v in Set.Ioc s u, F.im.generator a v (B v ω + A v ω) ∂occupationTimeMeasure T
        : ℝ) : ℂ) := by
    have hrint : Integrable (fun v => (F.re.generator a v (B v ω + A v ω) : ℂ))
        ((occupationTimeMeasure T).restrict (Set.Ioc s u)) := hgr.integrableOn.ofReal
    have hiint : Integrable (fun v => Complex.I * (F.im.generator a v (B v ω + A v ω) : ℂ))
        ((occupationTimeMeasure T).restrict (Set.Ioc s u)) := hgi.integrableOn.ofReal.const_mul _
    dsimp only [ComplexC12Function.generator]
    rw [integral_add hrint hiint, integral_const_mul]
    rw [integral_complex_ofReal
        (f := fun v => F.re.generator a v (B v ω + A v ω))
        (μ := (occupationTimeMeasure T).restrict (Set.Ioc s u)),
      integral_complex_ofReal
        (f := fun v => F.im.generator a v (B v ω + A v ω))
        (μ := (occupationTimeMeasure T).restrict (Set.Ioc s u))]
  dsimp only [ComplexC12Function.gradient]
  rw [hs.2 (Set.Ioc s u), htime]
  dsimp only [ComplexC12Function.eval]
  have hrC := congrArg Complex.ofReal (her s u hsu)
  have hiC := congrArg Complex.ofReal (hei s u hsu)
  push_cast at hrC hiC ⊢
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination hrC + Complex.I * hiC

/-- Complex product rule for two functions with `C^{1,2}` real and
imaginary parts. The extra time drift is the bilinear covariance
contraction, without complex conjugation. This is the complex product
rule of [BI-3.4a] used for the density times exponential test in [BI-4.5]
by P18. Local Brownian integrals are taken separately in real and
imaginary parts; one event gives all endpoints, including bounded stops. -/
theorem ito_complex_product_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u : Set.Iic T, Measurable[ℱ u.val] (A u))
    (F G : ComplexC12Function ι T) :
    let X := fun u ω => B u ω + A u ω
    ∃ I J : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => (F.productGradient G u (X u ω) (EuclideanSpace.single i 1)).re) (I i)) ∧
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => (F.productGradient G u (X u ω) (EuclideanSpace.single i 1)).im) (J i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.productGradient G u (X u ω)) ∧
        Integrable (fun u => F.productGenerator G a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.eval u (X u ω) * G.eval u (X u ω) - F.eval s (X s ω) * G.eval s (X s ω) =
            (∑ i, (((I i u ω - I i s ω : ℝ) : ℂ) +
              Complex.I * ((J i u ω - J i s ω : ℝ) : ℂ))) +
            (∫ᵛ v in Set.Ioc s u, F.productGradient G v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℂ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc s u, F.productGenerator G a v (X v ω)
              ∂occupationTimeMeasure T  := by
  have hsym i j : a i j = a j i := hB.posSemidef.isHermitian.apply j i
  have hm := ito_complex_provider hB A hA hAadapted (F.mul G)
  have hGr (u : Set.Iic T) (x v : EuclideanSpace ℝ ι) :
      (F.mul G).re.gradient u x v = (F.productGradient G u x v).re := by
    rw [← ComplexC12Function.gradient_re, ComplexC12Function.mul_gradient]
  have hGi (u : Set.Iic T) (x v : EuclideanSpace ℝ ι) :
      (F.mul G).im.gradient u x v = (F.productGradient G u x v).im := by
    rw [← ComplexC12Function.gradient_im, ComplexC12Function.mul_gradient]
  simp only [hGr, hGi, ComplexC12Function.mul_eval, ComplexC12Function.mul_gradient,
    ComplexC12Function.mul_generator F G a hsym] at hm
  exact hm

end PathLaws

end
