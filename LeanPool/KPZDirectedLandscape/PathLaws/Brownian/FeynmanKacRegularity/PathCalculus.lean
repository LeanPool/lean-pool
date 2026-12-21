/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.BrownianMoments

/-!
# Differentiation and continuity of translated path integrals

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

-- Cache the nested operator norm structure before requesting its continuous enorm.
noncomputable local instance pathCalculusSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A bounded continuous first derivative passes through the integral along
a translated continuous path on the compact time interval. This is the
pathwise differentiation step of [BI-4.5]. -/
theorem hasFDerivAt_time_integral_translate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : E → F) (hφ : ContDiff ℝ 1 φ) (b : ℝ)
    (hb : ∀ y, ‖fderiv ℝ φ y‖ ≤ b) (q : ℝ≥0) (z : C(Iic q, E)) (x : E) :
    Integrable (fun u : Iic q => φ (x + z u)) (occupationTimeMeasure q) ∧
    Integrable (fun u : Iic q => fderiv ℝ φ (x + z u)) (occupationTimeMeasure q) ∧
    HasFDerivAt (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q)
      (∫ u : Iic q, fderiv ℝ φ (x + z u) ∂occupationTimeMeasure q) x := by
  -- Both the integrand and its spatial derivative are continuous in time.
  have hc (y : E) : Continuous (fun u : Iic q => φ (y + z u)) :=
    hφ.continuous.comp (continuous_const.add z.continuous)
  have hc' (y : E) : Continuous (fun u : Iic q => fderiv ℝ φ (y + z u)) :=
    (hφ.continuous_fderiv one_ne_zero).comp (continuous_const.add z.continuous)
  have hint : Integrable (fun u : Iic q => φ (x + z u)) (occupationTimeMeasure q) :=
    (hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint' : Integrable (fun u : Iic q => fderiv ℝ φ (x + z u))
      (occupationTimeMeasure q) :=
    (hc' x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint, hint', ?_⟩
  -- The global derivative bound is an integrable constant on this finite carrier.
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) (bound := fun _ => b) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    hint (hc' x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u y _ => hb (y + z u)) (integrable_const b)
  filter_upwards with u
  intro y _
  simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
    ((hφ.differentiable one_ne_zero (y + z u)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (z u)))

/-- Integrating a translated twice continuously differentiable function
preserves its two spatial derivatives, with their literal integral formulas.
This is the pathwise running-potential calculation in [BI-4.5]. -/
theorem contDiff_two_time_integral_translate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : E → F) (hφ : ContDiff ℝ 2 φ) (b : ℝ)
    (hb : ∀ y, ‖fderiv ℝ φ y‖ ≤ b)
    (hb' : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ b)
    (q : ℝ≥0) (z : C(Iic q, E)) :
    (∀ x, Integrable (fun u : Iic q => φ (x + z u)) (occupationTimeMeasure q) ∧
      Integrable (fun u : Iic q => fderiv ℝ φ (x + z u)) (occupationTimeMeasure q) ∧
      Integrable (fun u : Iic q => fderiv ℝ (fderiv ℝ φ) (x + z u))
        (occupationTimeMeasure q)) ∧
    ContDiff ℝ 2 (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q) ∧
    (∀ x, fderiv ℝ (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q) x =
      ∫ u : Iic q, fderiv ℝ φ (x + z u) ∂occupationTimeMeasure q) ∧
    (∀ x, fderiv ℝ (fderiv ℝ
      (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q)) x =
      ∫ u : Iic q, fderiv ℝ (fderiv ℝ φ) (x + z u) ∂occupationTimeMeasure q) := by
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hd (x : E) := hasFDerivAt_time_integral_translate φ
    (hφ.of_le (by norm_num)) b hb q z x
  have hd' (x : E) := hasFDerivAt_time_integral_translate (fderiv ℝ φ) hφ' b hb' q z x
  have heq : fderiv ℝ (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q) =
      (fun y => ∫ u : Iic q, fderiv ℝ φ (y + z u) ∂occupationTimeMeasure q) :=
    funext fun x => (hd x).2.2.fderiv
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ
      (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q)) x =
      ∫ u : Iic q, fderiv ℝ (fderiv ℝ φ) (x + z u) ∂occupationTimeMeasure q := by
    rw [heq]
    exact (hd' x).2.2.fderiv
  -- Dominated continuity of the Hessian closes the C² characterization.
  have hcsecond : Continuous (fun x =>
      ∫ u : Iic q, fderiv ℝ (fderiv ℝ φ) (x + z u) ∂occupationTimeMeasure q) :=
    continuous_of_dominated
      (fun x => ((hφ'.continuous_fderiv one_ne_zero).comp
        (continuous_const.add z.continuous)).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun u => hb' (x + z u)) (integrable_const b)
      (Filter.Eventually.of_forall fun u =>
        (hφ'.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const))
  have hc : ContDiff ℝ 1 (fderiv ℝ
      (fun y => ∫ u : Iic q, φ (y + z u) ∂occupationTimeMeasure q)) := by
    apply contDiff_one_iff_fderiv.mpr
    constructor
    · rw [heq]
      exact fun x => (hd' x).2.2.differentiableAt
    · simpa only [funext hsecond] using hcsecond
  refine ⟨fun x => ⟨(hd x).1, (hd x).2.1, (hd' x).2.1⟩,
    ?_, fun x => (hd x).2.2.fderiv, hsecond⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  exact ⟨fun x => (hd x).2.2.differentiableAt, by simp, hc⟩

/-- The literal continuous-path weight is twice continuously differentiable
in its start. Its first derivative differentiates the running potential and
terminal log reward, with all time integrability included; [BI-4.5]. -/
theorem continuousPathWeight_spatial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V G : C(E, ℝ)) (hV : ContDiff ℝ 2 V) (hG : ContDiff ℝ 2 G)
    (b : ℝ) (hb : ∀ y, ‖fderiv ℝ V y‖ ≤ b)
    (hb' : ∀ y, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ b)
    (q : ℝ≥0) (z : C(Iic q, E)) :
    (∀ x, Integrable (fun u : Iic q => V (x + z u)) (occupationTimeMeasure q) ∧
      Integrable (fun u : Iic q => fderiv ℝ V (x + z u)) (occupationTimeMeasure q) ∧
      Integrable (fun u : Iic q => fderiv ℝ (fderiv ℝ V) (x + z u))
        (occupationTimeMeasure q)) ∧
    ContDiff ℝ 2 (fun y => continuousPathWeight V G q y z) ∧
    (∀ x v, Integrable (fun u : Iic q => fderiv ℝ V (x + z u) v)
        (occupationTimeMeasure q) ∧
      fderiv ℝ (fun y => continuousPathWeight V G q y z) x v =
        continuousPathWeight V G q x z *
          ((∫ u : Iic q, fderiv ℝ V (x + z u) v ∂occupationTimeMeasure q) +
            fderiv ℝ G (x + z ⟨q, le_rfl⟩) v)) := by
  obtain ⟨hint, hc, hd, _⟩ := contDiff_two_time_integral_translate V hV b hb hb' q z
  -- The translated log reward and running integral are C², hence so is their exponential.
  have hgc : ContDiff ℝ 2 (fun y => G (y + z ⟨q, le_rfl⟩)) :=
    hG.comp (contDiff_id.add contDiff_const)
  have hweight : ContDiff ℝ 2 (fun y => continuousPathWeight V G q y z) :=
    (hc.add hgc).exp
  refine ⟨hint, hweight, ?_⟩
  intro x v
  have ht := hasFDerivAt_time_integral_translate V (hV.of_le (by norm_num)) b hb q z x
  have hg : HasFDerivAt (fun y => G (y + z ⟨q, le_rfl⟩))
      (fderiv ℝ G (x + z ⟨q, le_rfl⟩)) x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      ((hG.differentiable (by norm_num) (x + z ⟨q, le_rfl⟩)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (z ⟨q, le_rfl⟩)))
  have hw := (ht.2.2.add hg).exp
  have hvint := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hint x).2.1
  refine ⟨hvint, ?_⟩
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hw.fderiv
  have he' : fderiv ℝ (fun y => continuousPathWeight V G q y z) x v =
      continuousPathWeight V G q x z *
        ((∫ u : Iic q, fderiv ℝ V (x + z u) ∂occupationTimeMeasure q) v +
          fderiv ℝ G (x + z ⟨q, le_rfl⟩) v) := by
    convert! he using 1
  rw [ContinuousLinearMap.integral_apply (hint x).2.1 v] at he'
  exact he'

/-- The second spatial derivative of the continuous-path exponential weight
is the product of its log derivatives plus its log Hessian. All directional
time integrals are integrable. This is the second pathwise differentiation
in [BI-4.5], before taking the Brownian expectation. -/
theorem continuousPathWeight_second {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V G : C(E, ℝ)) (hV : ContDiff ℝ 2 V) (hG : ContDiff ℝ 2 G)
    (b : ℝ) (hb : ∀ y, ‖fderiv ℝ V y‖ ≤ b)
    (hb' : ∀ y, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ b)
    (q : ℝ≥0) (z : C(Iic q, E)) :
    (∀ x v, Integrable (fun u : Iic q => fderiv ℝ V (x + z u) v)
      (occupationTimeMeasure q)) ∧
    ∀ x v w, Integrable (fun u : Iic q => fderiv ℝ (fderiv ℝ V) (x + z u) v w)
        (occupationTimeMeasure q) ∧
      fderiv ℝ (fderiv ℝ (fun y => continuousPathWeight V G q y z)) x v w =
        continuousPathWeight V G q x z *
          (((∫ u : Iic q, fderiv ℝ V (x + z u) v ∂occupationTimeMeasure q) +
              fderiv ℝ G (x + z ⟨q, le_rfl⟩) v) *
            ((∫ u : Iic q, fderiv ℝ V (x + z u) w ∂occupationTimeMeasure q) +
              fderiv ℝ G (x + z ⟨q, le_rfl⟩) w) +
            (∫ u : Iic q, fderiv ℝ (fderiv ℝ V) (x + z u) v w
              ∂occupationTimeMeasure q) +
            fderiv ℝ (fderiv ℝ G) (x + z ⟨q, le_rfl⟩) v w) := by
  obtain ⟨hint, hweight, hfirst⟩ := continuousPathWeight_spatial V G hV hG b hb hb' q z
  let W := fun y => continuousPathWeight V G q y z
  let L := fun y => (∫ u : Iic q, fderiv ℝ V (y + z u) ∂occupationTimeMeasure q) +
    fderiv ℝ G (y + z ⟨q, le_rfl⟩)
  let M := fun y => (∫ u : Iic q, fderiv ℝ (fderiv ℝ V) (y + z u)
    ∂occupationTimeMeasure q) + fderiv ℝ (fderiv ℝ G) (y + z ⟨q, le_rfl⟩)
  have hL (x v) : L x v =
      (∫ u : Iic q, fderiv ℝ V (x + z u) v ∂occupationTimeMeasure q) +
        fderiv ℝ G (x + z ⟨q, le_rfl⟩) v := by
    dsimp only [L]
    rw [add_apply, ContinuousLinearMap.integral_apply (hint x).2.1 v]
  have heq : fderiv ℝ W = fun y => W y • L y := by
    funext y
    ext v
    simpa only [smul_apply, smul_eq_mul, hL] using (hfirst y v).2
  have hdW (x) : HasFDerivAt W (W x • L x) x := by
    have hdx : fderiv ℝ W x = W x • L x := congrFun heq x
    rw [← hdx]
    exact (hweight.differentiable (by norm_num) x).hasFDerivAt
  -- Differentiate the log gradient by differentiating its two summands.
  have hV' : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hdL (x) : HasFDerivAt L (M x) x := by
    have ht := hasFDerivAt_time_integral_translate (fderiv ℝ V) hV' b hb' q z x
    have hg : HasFDerivAt (fun y => fderiv ℝ G (y + z ⟨q, le_rfl⟩))
        (fderiv ℝ (fderiv ℝ G) (x + z ⟨q, le_rfl⟩)) x := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        ((hG'.differentiable one_ne_zero (x + z ⟨q, le_rfl⟩)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const (z ⟨q, le_rfl⟩)))
    exact ht.2.2.add hg
  refine ⟨fun x v => (hfirst x v).1, ?_⟩
  intro x v w
  have hv : Integrable (fun u : Iic q => fderiv ℝ (fderiv ℝ V) (x + z u) v)
      (occupationTimeMeasure q) :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).integrable_comp (hint x).2.2
  have hvw := (ContinuousLinearMap.apply ℝ ℝ w).integrable_comp hv
  have hM : M x v w =
      (∫ u : Iic q, fderiv ℝ (fderiv ℝ V) (x + z u) v w ∂occupationTimeMeasure q) +
        fderiv ℝ (fderiv ℝ G) (x + z ⟨q, le_rfl⟩) v w := by
    dsimp only [M]
    rw [add_apply, add_apply, ContinuousLinearMap.integral_apply (hint x).2.2 v,
      ContinuousLinearMap.integral_apply hv w]
  -- The product rule for W times its log gradient gives the Hessian.
  have hprod := (hdW x).smul (hdL x)
  have hess : fderiv ℝ (fderiv ℝ W) x v w =
      (W x * L x v) * L x w + W x * M x v w := by
    rw [heq]
    convert! congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) hprod.fderiv using 1
    change (W x * L x v) * L x w + W x * M x v w =
      W x * M x v w + (W x * L x v) * L x w
    ring
  refine ⟨hvw, ?_⟩
  change fderiv ℝ (fderiv ℝ W) x v w = _
  rw [hess, hL, hL, hM]
  ring

/-- Local integrable domination of the first two derivatives permits twice
differentiating an expectation. This is the dominated-expectation step in
[BI-4.5]; the input includes measurability and integrability explicitly. -/
theorem contDiff_two_integral_of_dominated {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : Measure Ω) (f : E → Ω → F) (hc : ∀ ω, ContDiff ℝ 2 (fun x => f x ω))
    (hi : ∀ x, Integrable (f x) P)
    (hm : ∀ x, AEStronglyMeasurable (fun ω => fderiv ℝ (fun y => f y ω) x) P)
    (hm' : ∀ x, AEStronglyMeasurable
      (fun ω => fderiv ℝ (fderiv ℝ (fun y => f y ω)) x) P)
    (hb : ∀ x, ∃ g : Ω → ℝ, Integrable g P ∧ ∀ y ∈ Metric.ball x 1, ∀ ω,
      ‖fderiv ℝ (fun z => f z ω) y‖ ≤ g ω ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => f z ω)) y‖ ≤ g ω) :
    (∀ x, Integrable (fun ω => fderiv ℝ (fun y => f y ω) x) P ∧
      Integrable (fun ω => fderiv ℝ (fderiv ℝ (fun y => f y ω)) x) P) ∧
    ContDiff ℝ 2 (fun x => ∫ ω, f x ω ∂P) ∧
    (∀ x, fderiv ℝ (fun y => ∫ ω, f y ω ∂P) x =
      ∫ ω, fderiv ℝ (fun y => f y ω) x ∂P) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (fun y => ∫ ω, f y ω ∂P)) x =
      ∫ ω, fderiv ℝ (fderiv ℝ (fun y => f y ω)) x ∂P) := by
  -- Domination makes both derivative integrands integrable.
  have hint (x) : Integrable (fun ω => fderiv ℝ (fun y => f y ω) x) P ∧
      Integrable (fun ω => fderiv ℝ (fderiv ℝ (fun y => f y ω)) x) P := by
    obtain ⟨g, hg, hbound⟩ := hb x
    exact And.intro
      (hg.mono' (hm x) (Filter.Eventually.of_forall fun ω =>
        (hbound x (Metric.mem_ball_self zero_lt_one) ω).1))
      (hg.mono' (hm' x) (Filter.Eventually.of_forall fun ω =>
        (hbound x (Metric.mem_ball_self zero_lt_one) ω).2))
  -- Differentiate the expectation and then its first derivative.
  have hd (x) : HasFDerivAt (fun y => ∫ ω, f y ω ∂P)
      (∫ ω, fderiv ℝ (fun y => f y ω) x ∂P) x := by
    obtain ⟨g, hg, hbound⟩ := hb x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi x) (hm x)
      (Filter.Eventually.of_forall fun ω y hy => (hbound y hy ω).1) hg
      (Filter.Eventually.of_forall fun ω y _ => ((hc ω).differentiable (by norm_num) y).hasFDerivAt)
  have hd' (x) : HasFDerivAt
      (fun y => ∫ ω, fderiv ℝ (fun z => f z ω) y ∂P)
      (∫ ω, fderiv ℝ (fderiv ℝ (fun z => f z ω)) x ∂P) x := by
    obtain ⟨g, hg, hbound⟩ := hb x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall hm) (hint x).1 (hm' x)
      (Filter.Eventually.of_forall fun ω y hy => (hbound y hy ω).2) hg
      (Filter.Eventually.of_forall fun ω y _ =>
        (((hc ω).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable
          one_ne_zero y).hasFDerivAt)
  have heq := funext fun x => (hd x).fderiv
  have heq' (x) : fderiv ℝ (fderiv ℝ (fun y => ∫ ω, f y ω ∂P)) x =
      ∫ ω, fderiv ℝ (fderiv ℝ (fun y => f y ω)) x ∂P := by
    rw [heq]
    exact (hd' x).fderiv
  -- Dominated convergence gives continuity of the second derivative.
  have hcc : Continuous (fun x => ∫ ω, fderiv ℝ (fderiv ℝ (fun y => f y ω)) x ∂P) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g, hg, hbound⟩ := hb x
    exact continuousAt_of_dominated (Filter.Eventually.of_forall hm')
      ((show ∀ᶠ y in nhds x, y ∈ Metric.ball x 1 from Metric.ball_mem_nhds x zero_lt_one).mono fun y
        hy =>
        Filter.Eventually.of_forall fun ω => (hbound y hy ω).2) hg
      (Filter.Eventually.of_forall fun ω =>
        (((hc ω).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous_fderiv
          one_ne_zero).continuousAt)
  refine ⟨hint, ?_, fun x => (hd x).fderiv, heq'⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨fun x => (hd x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_, ?_⟩⟩
  · rw [heq]
    exact fun x => (hd' x).differentiableAt
  · simpa only [funext heq'] using hcc

/-- The actual finite time integral is the ordinary real interval integral, with both integrability
assertions; [BI-4.5]. -/
theorem time_integral_real_formula {E Z : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (φ : E → Z) (hφ : Continuous φ) (X : C(ℝ≥0, E)) (q : ℝ≥0) :
    Integrable (fun u : Iic q => φ (X u.1)) (occupationTimeMeasure q) ∧
    IntervalIntegrable (fun r : ℝ => φ (X r.toNNReal)) volume 0 (q : ℝ) ∧
    (∫ u : Iic q, φ (X u.1) ∂occupationTimeMeasure q) =
      ∫ r : ℝ in 0..(q : ℝ), φ (X r.toNNReal) := by
  let f := fun r : ℝ => φ (X r.toNNReal)
  have hc : Continuous f := hφ.comp (X.continuous.comp continuous_real_toNNReal)
  have ht : Continuous (fun u : Iic q => φ (X u.1)) :=
    hφ.comp (X.continuous.comp continuous_subtype_val)
  refine ⟨ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hc.intervalIntegrable _ _, ?_⟩
  have hm : MeasurableEmbedding (fun u : Iic q => (u.1 : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp
      isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hp : MeasurePreserving (fun u : Iic q => (u.1 : ℝ)) (occupationTimeMeasure q)
      (volume.restrict (Icc 0 (q : ℝ))) :=
    ⟨hm.measurable, OccupationExponential.map_occupationTimeMeasure q⟩
  have he := hp.integral_comp hm f
  have heval (u : Iic q) : f (u.1 : ℝ) = φ (X u.1) := by
    exact congrArg (fun t : ℝ≥0 => φ (X t)) Real.toNNReal_coe
  calc
    _ = ∫ u : Iic q, f (u.1 : ℝ) ∂occupationTimeMeasure q :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => (heval u).symm)
    _ = ∫ r in Icc 0 (q : ℝ), f r := he
    _ = ∫ r in Ioc 0 (q : ℝ), f r := integral_Icc_eq_integral_Ioc
    _ = ∫ r in 0..(q : ℝ), f r := by
      convert! (intervalIntegral.integral_of_le (f := f) (μ := volume) q.2).symm using 1

/-- A continuous family of continuous paths has continuous running integrals as the upper time
varies; [BI-4.5]. -/
theorem continuous_time_integral {A E Z : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] [NormedAddCommGroup E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (φ : E → Z) (hφ : Continuous φ) (X : A → C(ℝ≥0, E))
    (hX : Continuous (fun p : A × ℝ≥0 => X p.1 p.2)) :
    Continuous (fun p : ℝ≥0 × A => ∫ u : Iic p.1, φ (X p.2 u.1) ∂occupationTimeMeasure p.1) := by
  have hc : Continuous (fun p : (ℝ≥0 × A) × ℝ => φ (X p.1.2 p.2.toNNReal)) :=
    hφ.comp (hX.comp (continuous_fst.snd.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (f := fun p : ℝ≥0 × A => fun r : ℝ => φ (X p.2 r.toNNReal))
    (a₀ := 0) hc (NNReal.continuous_coe.comp continuous_fst)
  convert! hi using 1
  funext p
  exact (time_integral_real_formula φ hφ (X p.2) p.1).2.2

/-- The occupation time measure has the length of its finite time interval;
the normalization used in [BI-4.5]. -/
theorem occupationTimeMeasure_real_univ (q : ℝ≥0) :
    (occupationTimeMeasure q).real univ = q := by
  have hm := congrArg (fun ν : Measure ℝ => ν univ)
    (OccupationExponential.map_occupationTimeMeasure q)
  rw [Measure.map_apply
    (show Measurable (fun u : Iic q => (u.1 : ℝ)) from by fun_prop) MeasurableSet.univ] at hm
  have hm' : occupationTimeMeasure q univ = ENNReal.ofReal (q : ℝ) := by
    simpa only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, sub_zero] using hm
  rw [measureReal_def, hm']
  convert! ENNReal.toReal_ofReal (show 0 ≤ (q : ℝ) from q.2) using 1

/-- A common integrable bound on each spatial unit ball gives joint continuity
of a parameterized expectation. This is the dominated-convergence step in [BI-4.5]. -/
theorem continuous_integral_of_spatial_local_domination
    {A E Ω Z : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [NormedAddCommGroup E] [MeasurableSpace Ω]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : Measure Ω) (F : A × E → Ω → Z)
    (hm : ∀ p, AEStronglyMeasurable (F p) P)
    (hc : ∀ ω, Continuous (fun p => F p ω))
    (hdom : ∀ x, ∃ g : Ω → ℝ, Integrable g P ∧
      ∀ a y, y ∈ Metric.ball x 1 → ∀ ω, ‖F (a, y) ω‖ ≤ g ω) :
    Continuous (fun p => ∫ ω, F p ω ∂P) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨g, hg, hb⟩ := hdom p.2
  apply continuousAt_of_dominated (bound := g) (Filter.Eventually.of_forall hm) _ hg
    (Filter.Eventually.of_forall fun ω => (hc ω).continuousAt)
  filter_upwards [continuous_snd.continuousAt.eventually
    (Metric.ball_mem_nhds p.2 zero_lt_one)] with y hy
  exact Filter.Eventually.of_forall fun ω => hb y.1 y.2 hy ω

/-- Brownian averaging preserves joint continuity for a continuous family
with a uniform exponential spatial bound; [BI-4.5]. -/
theorem continuous_brownian_expectation {ι A Z : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace A] [FirstCountableTopology A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) P)
    (F : A × EuclideanSpace ℝ ι → Z) (hF : Continuous F)
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hbound : ∀ a x, ‖F (a, x)‖ ≤ C * Real.exp (b * ‖x‖)) :
    Continuous (fun p : (A × Iic T) × EuclideanSpace ℝ ι =>
      ∫ w, F (p.1.1, p.2 + brownianVectorEval p.1.2.1 w) ∂P) := by
  -- Brownian evaluation makes the translated integrand jointly continuous.
  have hv : Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) :=
    continuous_brownianVectorEval
  apply continuous_integral_of_spatial_local_domination P _
    (fun p => (hF.comp (continuous_const.prodMk (continuous_const.add
      (hv.comp (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
    (fun w => hF.comp (continuous_fst.fst.prodMk (continuous_snd.add
      (hv.comp (continuous_fst.snd.subtype_val.prodMk continuous_const)))))
  intro x
  -- A common exponential envelope gives local dominated continuity.
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  refine ⟨fun w => (C * Real.exp (b * (‖x‖ + 1))) * Real.exp (b * R w),
    (exp_prefix_norm_integrable hB b hb).const_mul _, ?_⟩
  intro a y hy w
  change ‖F (a.1, y + brownianVectorEval a.2.1 w)‖ ≤ _
  have hyx : ‖y‖ ≤ ‖x‖ + 1 := by
    have hn := norm_add_le x (y - x)
    have hdist := (Metric.mem_ball.mp hy).le
    rw [add_sub_cancel] at hn
    exact hn.trans (add_le_add_right hdist ‖x‖)
  have hn : ‖y + brownianVectorEval a.2.1 w‖ ≤ ‖x‖ + 1 + R w :=
    (norm_add_le _ _).trans (add_le_add hyx ((vectorPathOn T w).norm_coe_le_norm a.2))
  calc
    _ ≤ C * Real.exp (b * ‖y + brownianVectorEval a.2.1 w‖) := hbound _ _
    _ ≤ C * Real.exp (b * (‖x‖ + 1 + R w)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hb)) hC
    _ = _ := by simp only [mul_add, Real.exp_add, mul_assoc]

/-- The first two spatial derivatives of the logarithm of a positive `C²`
function, in the operator form used in [BI-4.5]. -/
theorem log_spatial_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ 2 (fun x => Real.log (f x)) ∧
    (∀ x, fderiv ℝ (fun y => Real.log (f y)) x = (f x)⁻¹ • fderiv ℝ f x) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (fun y => Real.log (f y))) x =
      (-(f x ^ 2)⁻¹) • (fderiv ℝ f x).smulRight (fderiv ℝ f x) +
        (f x)⁻¹ • fderiv ℝ (fderiv ℝ f) x) := by
  have hd (x) := (hf.differentiable (by norm_num) x).hasFDerivAt
  have he (x) : fderiv ℝ (fun y => Real.log (f y)) x = (f x)⁻¹ • fderiv ℝ f x :=
    ((hd x).log (hpos x).ne').fderiv
  refine ⟨hf.log (fun x => (hpos x).ne'), he, ?_⟩
  intro x
  have hinv : HasFDerivAt (fun y => (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x := by
    convert! (hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x (hd x) using 1
  have hd' := ((hf.fderiv_right (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  rw [funext he]
  convert! (hinv.smul hd').fderiv using 1
  ext v z
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end PathLaws.FeynmanKacRegularityAux

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory Set Filter

/-- A continuous increment kernel gives the time derivative on a closed slab.
Rescaling to the unit interval treats positive increments and the same identity
based at `q-h` for negative increments, as in [BI-4.5]. -/
theorem hasDerivWithinAt_of_increment_integral (T : ℝ) (H : ℝ → ℝ)
    (K : ℝ × ℝ → ℝ) (hK : Continuous K)
    (hinc : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, a ≤ b →
      IntervalIntegrable (fun v => K (a, v)) MeasureTheory.volume 0 (b - a) ∧
      H b - H a = ∫ v in (0 : ℝ)..(b - a), K (a, v))
    (q : ℝ) (hq : q ∈ Set.Icc 0 T) :
    HasDerivWithinAt H (K (q, 0)) (Set.Icc 0 T) q := by
  -- The average over a shrinking interval is continuous in its base and length.
  let J := fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..1, K (p.1, p.2 * v)
  have hJ : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun p : ℝ × ℝ => fun v => K (p.1, p.2 * v))
      (a₀ := 0) (hK.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.mul continuous_snd))) continuous_const
  have hJ0 : J (q, 0) = K (q, 0) := by
    simp only [J, zero_mul, intervalIntegral.integral_const, sub_zero, one_smul]
  have hscale (a b : ℝ) : (∫ v in (0 : ℝ)..(b - a), K (a, v)) =
      (b - a) * J (a, b - a) := by
    simpa only [smul_eq_mul, mul_zero, mul_one, J] using
      (intervalIntegral.smul_integral_comp_mul_left (fun v => K (a, v)) (b - a)
        (a := (0 : ℝ)) (b := 1)).symm
  have hmap : Continuous (fun r : ℝ => (min q r, |r - q|)) :=
    (continuous_const.min continuous_id).prodMk (continuous_id.sub continuous_const).abs
  have ht := (hJ.comp hmap).continuousAt.tendsto.mono_left
    (show nhdsWithin q (Icc 0 T \ {q}) ≤ nhds q from nhdsWithin_le_nhds)
  have hlim : Filter.Tendsto (fun r : ℝ => J (min q r, |r - q|))
      (nhdsWithin q (Icc 0 T \ {q})) (nhds (K (q, 0))) := by
    simpa only [Function.comp_def, min_self, sub_self, abs_zero, hJ0] using ht
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrq : r ≠ q := by simpa only [mem_singleton_iff] using hr.2
  symm
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hrq with hleft | hright
  · -- For the left derivative, the increment identity starts at r = q-h.
    have he := (hinc r hr.1 q hq hleft.le).2
    rw [hscale] at he
    rw [min_eq_right hleft.le, abs_of_neg (sub_neg.mpr hleft)]
    apply (div_eq_iff (sub_ne_zero.mpr hrq)).mpr
    have hd : -(r - q) = q - r := by ring
    rw [hd]
    linarith only [he]
  · have he := (hinc q hq r hr.1 hright.le).2
    rw [hscale] at he
    rw [min_eq_left hright.le, abs_of_pos (sub_pos.mpr hright)]
    exact (div_eq_iff (sub_ne_zero.mpr hrq)).mpr (by linarith only [he])

end PathLaws.FeynmanKacRegularityAux

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory Set
open scoped NNReal ENNReal

/-- A continuous real-time integrand has the same finite-horizon occupation
integral and ordinary interval integral, with both integrability conditions;
this is the time-carrier conversion in [BI-4.5]. -/
theorem occupation_integral_eq_interval (g : ℝ → ℝ) (hg : Continuous g) (q : ℝ≥0) :
    Integrable (fun u : Iic q => g (u.1 : ℝ)) (occupationTimeMeasure q) ∧
    IntervalIntegrable g volume 0 (q : ℝ) ∧
    (∫ u : Iic q, g (u.1 : ℝ) ∂occupationTimeMeasure q) = ∫ r in (0 : ℝ)..q, g r := by
  let X : C(ℝ≥0, ℝ) := ⟨fun u => (u : ℝ), NNReal.continuous_coe⟩
  have he := time_integral_real_formula g hg X q
  refine ⟨he.1, hg.intervalIntegrable _ _, he.2.2.trans ?_⟩
  apply intervalIntegral.integral_congr
  intro r hr
  have hr0 : 0 ≤ r := (uIcc_of_le q.2 ▸ hr).1
  exact congrArg g (Real.coe_toNNReal r hr0)

end PathLaws.FeynmanKacRegularityAux
