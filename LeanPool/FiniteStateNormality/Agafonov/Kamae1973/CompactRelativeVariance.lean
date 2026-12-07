/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRelativeExpectedLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Variance bounds for centered conditional windows

For the nonstationary relative Bernoulli product, centered observables of
disjoint windows are independent and have mean zero. Only overlapping
windows can contribute to the second moment of a finite sum. Since each
continuous observable is bounded on the compact finite-window space, the
number of overlapping pairs gives a linear second-moment bound. This is
Kamae (1973), Section 1, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

/-- The centered value of a finite-window observable under the relative
Bernoulli product. Kamae (1973), Section 1, pp. 123–124. -/
noncomputable def centeredRelativeWindow
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ)
    (i : ℕ) (ω : ℕ → X) : ℝ :=
  F (compactWindow ω i r) -
    relativeWindowExpectation P q r F
      (fun j : Fin r => y (i + j.val))

/-- The bounded continuous representative of a continuous observable on a
compact finite-window space. -/
private noncomputable def relativeWindowBoundedFunction
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : ℕ) (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    BoundedContinuousFunction (Fin r → X) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩

/-- Evaluation on a finite window is continuous in the sequence variable. -/
private theorem relativeWindow_continuous
    {X : Type*} [TopologicalSpace X]
    (i r : ℕ) :
    Continuous (fun ω : ℕ → X => compactWindow ω i r) := by
  apply continuous_pi
  intro j
  exact continuous_apply (i + j.val)

/-- A conditional finite-window expectation is bounded by the uniform norm
of its observable. -/
private theorem relativeWindowExpectation_abs_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (F : (Fin r → X) → ℝ) (hF : Continuous F)
    (u : Fin r → Fin q.size) :
    |relativeWindowExpectation P q r F u| ≤
      ‖relativeWindowBoundedFunction r F hF‖ := by
  classical
  let f := relativeWindowBoundedFunction r F hF
  let ν : Measure (Fin r → X) :=
    Measure.pi (fun j : Fin r => conditionalCellMeasure P q (u j))
  let : ∀ j : Fin r, IsProbabilityMeasure (conditionalCellMeasure P q (u j)) :=
    fun j => conditionalCellMeasure_probability P q (u j)
  have hInt : Integrable F ν :=
    BoundedContinuousFunction.integrable ν f
  have hNormInt : Integrable (fun w : Fin r → X => ‖F w‖) ν :=
    hInt.norm
  have hConst : Integrable (fun _ : Fin r → X => ‖f‖) ν :=
    integrable_const _
  have hpoint : ∀ w : Fin r → X, ‖F w‖ ≤ ‖f‖ := by
    intro w
    change ‖f w‖ ≤ ‖f‖
    exact f.norm_coe_le_norm w
  have hnorm :
      ‖∫ w : Fin r → X, F w ∂ν‖ ≤ ‖f‖ := by
    calc
      ‖∫ w : Fin r → X, F w ∂ν‖ ≤
          ∫ w : Fin r → X, ‖F w‖ ∂ν :=
        norm_integral_le_integral_norm F
      _ ≤ ∫ w : Fin r → X, ‖f‖ ∂ν :=
        integral_mono hNormInt hConst hpoint
      _ = ‖f‖ := by simp [ν]
  simpa [relativeWindowExpectation, ν, f, Real.norm_eq_abs] using hnorm

/-- The uncentered window observable is integrable under the relative
Bernoulli product, because it is bounded and measurable. -/
private theorem relativeWindowObservable_integrable
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    Integrable (fun ω : ℕ → X => F (compactWindow ω i r))
      (relativeBernoulliMeasure P q y) := by
  let f := relativeWindowBoundedFunction r F hF
  let : IsProbabilityMeasure (relativeBernoulliMeasure P q y) :=
    relativeBernoulli_probability P q y
  have hcont :
      Continuous (fun ω : ℕ → X => F (compactWindow ω i r)) :=
    hF.comp (relativeWindow_continuous i r)
  refine Integrable.of_bound hcont.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun ω => ?_)
  change ‖f (compactWindow ω i r)‖ ≤ ‖f‖
  exact f.norm_coe_le_norm _

/-- The centered window observable is uniformly bounded by twice the
uniform norm of the original observable. -/
private theorem centeredRelativeWindow_abs_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F)
    (i : ℕ) (ω : ℕ → X) :
    |centeredRelativeWindow P q y r F i ω| ≤
      2 * ‖relativeWindowBoundedFunction r F hF‖ := by
  let f := relativeWindowBoundedFunction r F hF
  have hFbound : |F (compactWindow ω i r)| ≤ ‖f‖ := by
    calc
      |F (compactWindow ω i r)| =
          ‖f (compactWindow ω i r)‖ := by
            simp [f, relativeWindowBoundedFunction, Real.norm_eq_abs]
      _ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hexp := relativeWindowExpectation_abs_le P q r F hF
    (fun j : Fin r => y (i + j.val))
  change
    |F (compactWindow ω i r) -
      relativeWindowExpectation P q r F
        (fun j : Fin r => y (i + j.val))| ≤ 2 * ‖f‖
  calc
    |F (compactWindow ω i r) -
        relativeWindowExpectation P q r F
          (fun j : Fin r => y (i + j.val))| =
      |F (compactWindow ω i r) +
        -(relativeWindowExpectation P q r F
          (fun j : Fin r => y (i + j.val)))| := by rw [sub_eq_add_neg]
    _ ≤ |F (compactWindow ω i r)| +
        |relativeWindowExpectation P q r F
          (fun j : Fin r => y (i + j.val))| :=
        (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ ‖f‖ + ‖f‖ := add_le_add hFbound hexp
    _ = 2 * ‖f‖ := by ring

/-- The centered window observable is integrable under the relative
Bernoulli product. -/
theorem centeredRelativeWindow_integrable
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    Integrable (fun ω : ℕ → X =>
      centeredRelativeWindow P q y r F i ω)
      (relativeBernoulliMeasure P q y) := by
  let f := relativeWindowBoundedFunction r F hF
  let : IsProbabilityMeasure (relativeBernoulliMeasure P q y) :=
    relativeBernoulli_probability P q y
  have hcont :
      Continuous (fun ω : ℕ → X =>
        centeredRelativeWindow P q y r F i ω) := by
    change Continuous (fun ω : ℕ → X =>
      F (compactWindow ω i r) -
        relativeWindowExpectation P q r F
          (fun j : Fin r => y (i + j.val)))
    exact (hF.comp (relativeWindow_continuous i r)).sub continuous_const
  refine Integrable.of_bound hcont.aestronglyMeasurable (2 * ‖f‖)
    (Filter.Eventually.of_forall fun ω => ?_)
  have h := centeredRelativeWindow_abs_le P q y r F hF i ω
  simpa [f, Real.norm_eq_abs] using h

/-- Centered relative windows are bounded uniformly in the start index and
the sample. -/
theorem centeredRelativeWindow_uniformBound
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : ℕ) (ω : ℕ → X),
      |centeredRelativeWindow P q y r F i ω| ≤ B :=
  ⟨2 * ‖relativeWindowBoundedFunction r F hF‖, by positivity,
    fun i ω => centeredRelativeWindow_abs_le P q y r F hF i ω⟩

/-- Centering subtracts exactly the expectation of a finite window.
Kamae (1973), Section 1, pp. 123–124. -/
theorem centeredRelativeWindow_mean_zero
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (∫ ω : ℕ → X,
      centeredRelativeWindow P q y r F i ω ∂
      (relativeBernoulliMeasure P q y)) = 0 := by
  let μ := relativeBernoulliMeasure P q y
  let e := relativeWindowExpectation P q r F
    (fun j : Fin r => y (i + j.val))
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  have hFInt := relativeWindowObservable_integrable P q y r i F hF
  calc
    (∫ ω : ℕ → X,
      centeredRelativeWindow P q y r F i ω ∂μ) =
      (∫ ω : ℕ → X,
        (F (compactWindow ω i r) - e) ∂μ) := by
          rfl
    _ = (∫ ω : ℕ → X, F (compactWindow ω i r) ∂μ) -
        (∫ _ : ℕ → X, e ∂μ) :=
      integral_sub hFInt (integrable_const _)
    _ = e - e := by
      rw [relativeWindow_integral P q y r i F hF]
      simp [μ, e]
    _ = 0 := sub_self _

/-- The coordinate sigma-algebras of a product probability measure are
independent. -/
private abbrev relativeCoordinateMeasurableSpace
    {X : Type*} [MeasurableSpace X] (k : ℕ) :
    MeasurableSpace (ℕ → X) :=
  MeasurableSpace.comap (fun ω : ℕ → X => ω k) inferInstance

/-- Disjoint finite coordinate blocks generate independent sigma-algebras
under the relative Bernoulli product. -/
private theorem relativeCoordinateBlocks_independent
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i j : ℕ)
    (hij : i + r ≤ j) :
    Indep
      (⨆ k ∈ Set.range (fun a : Fin r => i + a.val),
        relativeCoordinateMeasurableSpace (X := X) k)
      (⨆ k ∈ Set.range (fun a : Fin r => j + a.val),
        relativeCoordinateMeasurableSpace (X := X) k)
      (relativeBernoulliMeasure P q y) := by
  classical
  let μ := relativeBernoulliMeasure P q y
  let μcoord : ℕ → Measure X :=
    fun k => conditionalCellMeasure P q (y k)
  let : ∀ k : ℕ, IsProbabilityMeasure (μcoord k) :=
    fun k => conditionalCellMeasure_probability P q (y k)
  have hcoord :
      iIndepFun (fun k (ω : ℕ → X) => ω k) μ := by
    simpa [μ, relativeBernoulliMeasure, μcoord] using
      (ProbabilityTheory.iIndepFun_infinitePi
        (P := μcoord) (X := fun _ (ω : X) => ω) (by fun_prop))
  have hcoordSpace :
      iIndep (fun k : ℕ =>
        relativeCoordinateMeasurableSpace (X := X) k) μ := by
    exact hcoord.iIndep
  have hcoord_le (k : ℕ) :
      relativeCoordinateMeasurableSpace (X := X) k ≤
        (inferInstance : MeasurableSpace (ℕ → X)) := by
    exact (measurable_pi_apply k).comap_le
  have hdisjoint :
      Disjoint
        (Set.range (fun a : Fin r => i + a.val))
        (Set.range (fun a : Fin r => j + a.val)) := by
    refine Set.disjoint_left.mpr ?_
    rintro k ⟨a, ha⟩ ⟨b, hb⟩
    have hab : i + a.val = j + b.val := by
      calc
        i + a.val = k := ha
        _ = j + b.val := hb.symm
    omega
  exact indep_iSup_of_disjoint hcoord_le hcoordSpace hdisjoint

/-- Centered observables of disjoint windows are independent. -/
private theorem centeredRelativeWindow_indepFun
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i j : ℕ)
    (hij : i + r ≤ j)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (fun ω : ℕ → X => centeredRelativeWindow P q y r F i ω) ⟂ᵢ[
      relativeBernoulliMeasure P q y]
    (fun ω : ℕ → X => centeredRelativeWindow P q y r F j ω) := by
  classical
  let S := Set.range (fun a : Fin r => i + a.val)
  let T := Set.range (fun a : Fin r => j + a.val)
  let mL : MeasurableSpace (ℕ → X) :=
    ⨆ k ∈ S, relativeCoordinateMeasurableSpace (X := X) k
  let mR : MeasurableSpace (ℕ → X) :=
    ⨆ k ∈ T, relativeCoordinateMeasurableSpace (X := X) k
  let μ := relativeBernoulliMeasure P q y
  have hBlock : Indep mL mR μ := by
    simpa [mL, mR, S, T] using
      relativeCoordinateBlocks_independent P q y r i j hij
  have hleftWindowMeas :
      Measurable[mL] (fun ω : ℕ → X => compactWindow ω i r) := by
    let : MeasurableSpace (ℕ → X) := mL
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le (i + a.val)
      (le_iSup_of_le (show i + a.val ∈ S from ⟨a, rfl⟩) le_rfl)
  have hrightWindowMeas :
      Measurable[mR] (fun ω : ℕ → X => compactWindow ω j r) := by
    let : MeasurableSpace (ℕ → X) := mR
    apply measurable_pi_iff.mpr
    intro a
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le (j + a.val)
      (le_iSup_of_le (show j + a.val ∈ T from ⟨a, rfl⟩) le_rfl)
  have hleftMeas :
      Measurable[mL]
        (fun ω : ℕ → X => centeredRelativeWindow P q y r F i ω) := by
    change Measurable[mL] (fun ω =>
      F (compactWindow ω i r) -
        relativeWindowExpectation P q r F
          (fun a : Fin r => y (i + a.val)))
    exact (hF.measurable.comp hleftWindowMeas).sub measurable_const
  have hrightMeas :
      Measurable[mR]
        (fun ω : ℕ → X => centeredRelativeWindow P q y r F j ω) := by
    change Measurable[mR] (fun ω =>
      F (compactWindow ω j r) -
        relativeWindowExpectation P q r F
          (fun a : Fin r => y (j + a.val)))
    exact (hF.measurable.comp hrightWindowMeas).sub measurable_const
  have hleftLe :
      MeasurableSpace.comap
        (fun ω : ℕ → X => centeredRelativeWindow P q y r F i ω)
        (inferInstance : MeasurableSpace ℝ) ≤ mL := by
    let : MeasurableSpace (ℕ → X) := mL
    exact measurable_iff_comap_le.mp hleftMeas
  have hrightLe :
      MeasurableSpace.comap
        (fun ω : ℕ → X => centeredRelativeWindow P q y r F j ω)
        (inferInstance : MeasurableSpace ℝ) ≤ mR := by
    let : MeasurableSpace (ℕ → X) := mR
    exact measurable_iff_comap_le.mp hrightMeas
  have hIndepScalars :
      Indep
        (MeasurableSpace.comap
          (fun ω : ℕ → X => centeredRelativeWindow P q y r F i ω) inferInstance)
        (MeasurableSpace.comap
          (fun ω : ℕ → X => centeredRelativeWindow P q y r F j ω) inferInstance)
        μ :=
    indep_of_indep_of_le hBlock hleftLe hrightLe
  exact (IndepFun_iff_Indep _ _ μ).2 hIndepScalars

/-- Centered observables of disjoint windows have zero covariance. Kamae
(1973), Section 1, pp. 123–124. -/
theorem centeredRelativeWindow_covariance_zero
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r i j : ℕ)
    (hij : i + r ≤ j)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    (∫ ω : ℕ → X,
      centeredRelativeWindow P q y r F i ω *
      centeredRelativeWindow P q y r F j ω ∂
      (relativeBernoulliMeasure P q y)) = 0 := by
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  have hIndep := centeredRelativeWindow_indepFun P q y r i j hij F hF
  have hleft := centeredRelativeWindow_integrable P q y r i F hF
  have hright := centeredRelativeWindow_integrable P q y r j F hF
  have hfactor :
      (∫ ω : ℕ → X,
        centeredRelativeWindow P q y r F i ω *
          centeredRelativeWindow P q y r F j ω ∂μ) =
      (∫ ω : ℕ → X,
        centeredRelativeWindow P q y r F i ω ∂μ) *
      (∫ ω : ℕ → X,
        centeredRelativeWindow P q y r F j ω ∂μ) :=
    hIndep.integral_mul_eq_mul_integral
      hleft.aestronglyMeasurable hright.aestronglyMeasurable
  rw [centeredRelativeWindow_mean_zero P q y r i F hF,
    centeredRelativeWindow_mean_zero P q y r j F hF] at hfactor
  simpa [μ] using hfactor

/-- The number of starts in a fixed window that overlap a given window is
at most twice the window length. -/
private theorem relativeWindowOverlapRow_card_le
    (N r i : ℕ) :
    ((Finset.range N).filter
      (fun j => i + r > j ∧ j + r > i)).card ≤ 2 * r := by
  classical
  let s : Finset ℕ := (Finset.range N).filter
    (fun j => i + r > j ∧ j + r > i)
  have hmap : Set.MapsTo (fun j : ℕ => j + r - i)
      (s : Set ℕ) (Finset.range (2 * r) : Set ℕ) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    omega
  have hinj : Set.InjOn (fun j : ℕ => j + r - i) (s : Set ℕ) := by
    intro a ha b hb hab
    simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    dsimp only at hab
    omega
  change s.card ≤ 2 * r
  calc
    s.card ≤ (Finset.range (2 * r)).card :=
      Finset.card_le_card_of_injOn (fun j : ℕ => j + r - i) hmap hinj
    _ = 2 * r := by simp

/-- A pair of centered bounded windows has a finite product integral. -/
private theorem centeredRelativeWindow_product_integrable
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i ω,
      |centeredRelativeWindow P q y r F i ω| ≤ B)
    (i j : ℕ) :
    Integrable
      (fun ω : ℕ → X =>
        centeredRelativeWindow P q y r F i ω *
          centeredRelativeWindow P q y r F j ω)
      (relativeBernoulliMeasure P q y) := by
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  have hi := centeredRelativeWindow_integrable P q y r i F hF
  have hj := centeredRelativeWindow_integrable P q y r j F hF
  refine Integrable.of_bound
    (hi.aestronglyMeasurable.mul hj.aestronglyMeasurable) (B ^ 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  calc
    ‖centeredRelativeWindow P q y r F i ω *
        centeredRelativeWindow P q y r F j ω‖ =
      |centeredRelativeWindow P q y r F i ω| *
        |centeredRelativeWindow P q y r F j ω| := by
          simp [Real.norm_eq_abs]
    _ ≤ B * B :=
      mul_le_mul (hbound i ω) (hbound j ω)
        (abs_nonneg _) hB
    _ = B ^ 2 := by ring

/-- The integral of a pair of centered windows is zero unless the windows
overlap; in the overlap case it is bounded above by the square of the
uniform centered bound. -/
private theorem centeredRelativeWindow_pair_integral_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F)
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ i ω,
      |centeredRelativeWindow P q y r F i ω| ≤ B)
    (i j : ℕ) :
    (∫ ω : ℕ → X,
      centeredRelativeWindow P q y r F i ω *
        centeredRelativeWindow P q y r F j ω
        ∂(relativeBernoulliMeasure P q y)) ≤
      if i + r > j ∧ j + r > i then B ^ 2 else 0 := by
  classical
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  have hInt := centeredRelativeWindow_product_integrable
    P q y r F hF B hB hbound i j
  split_ifs with hoverlap
  · have hconst : Integrable (fun _ : ℕ → X => B ^ 2) μ :=
      integrable_const _
    have hpoint : ∀ ω : ℕ → X,
        centeredRelativeWindow P q y r F i ω *
          centeredRelativeWindow P q y r F j ω ≤ B ^ 2 := by
      intro ω
      calc
        centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ≤
          |centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω| :=
          le_abs_self _
        _ = |centeredRelativeWindow P q y r F i ω| *
            |centeredRelativeWindow P q y r F j ω| := abs_mul _ _
        _ ≤ B * B := mul_le_mul (hbound i ω) (hbound j ω)
          (abs_nonneg _) hB
        _ = B ^ 2 := by ring
    have hle :
        (∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ) ≤ B ^ 2 := by
      calc
        (∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ) ≤
          (∫ ω : ℕ → X, B ^ 2 ∂μ) :=
            integral_mono hInt hconst hpoint
        _ = B ^ 2 := by simp [μ]
    exact hle
  · have hsep : i + r ≤ j ∨ j + r ≤ i := by omega
    rcases hsep with h | h
    · have hcov :
          (∫ ω : ℕ → X,
            centeredRelativeWindow P q y r F i ω *
              centeredRelativeWindow P q y r F j ω ∂μ) = 0 := by
        simpa [μ] using
          centeredRelativeWindow_covariance_zero P q y r i j h F hF
      exact hcov.le
    · have hcov :
          (∫ ω : ℕ → X,
            centeredRelativeWindow P q y r F i ω *
              centeredRelativeWindow P q y r F j ω ∂μ) = 0 := by
        simpa [μ, mul_comm] using
          centeredRelativeWindow_covariance_zero P q y r j i h F hF
      exact hcov.le

/-- The sum of the centered windows has a second moment bounded linearly
in the number of starting positions. Kamae (1973), Section 1,
pp. 123–124. -/
theorem relativeCenteredSum_secondMoment_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (y : ℕ → Fin q.size) (r : ℕ)
    (F : (Fin r → X) → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∫ ω : ℕ → X,
        (∑ i ∈ Finset.range N,
          centeredRelativeWindow P q y r F i ω) ^ 2 ∂
        (relativeBernoulliMeasure P q y)) ≤ C * (N : ℝ) := by
  classical
  let f := relativeWindowBoundedFunction r F hF
  let B : ℝ := 2 * ‖f‖
  let C : ℝ := (2 * (r : ℝ)) * B ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (i : ℕ) (ω : ℕ → X) :
      |centeredRelativeWindow P q y r F i ω| ≤ B := by
    simpa [B, f] using
      centeredRelativeWindow_abs_le P q y r F hF i ω
  refine ⟨C, hC, ?_⟩
  intro N
  let μ := relativeBernoulliMeasure P q y
  let : IsProbabilityMeasure μ := relativeBernoulli_probability P q y
  let s : Finset ℕ := Finset.range N
  have hprodInt (i j : ℕ) :
      Integrable
        (fun ω : ℕ → X =>
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω) μ := by
    simpa [μ] using
      centeredRelativeWindow_product_integrable
        P q y r F hF B hB hbound i j
  have hpair (i j : ℕ) :
      (∫ ω : ℕ → X,
        centeredRelativeWindow P q y r F i ω *
          centeredRelativeWindow P q y r F j ω ∂μ) ≤
        if i + r > j ∧ j + r > i then B ^ 2 else 0 := by
    simpa [μ] using
      centeredRelativeWindow_pair_integral_le
        P q y r F hF B hB hbound i j
  have hrow (i : ℕ) (hi : i ∈ s) :
      (∑ j ∈ s,
        ∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ) ≤
        (2 * (r : ℝ)) * B ^ 2 := by
    calc
      _ ≤ ∑ j ∈ s, (if i + r > j ∧ j + r > i then B ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hpair i j
      _ = ((s.filter (fun j => i + r > j ∧ j + r > i)).card : ℝ) *
          B ^ 2 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ (2 * (r : ℝ)) * B ^ 2 := by
        gcongr
        exact_mod_cast relativeWindowOverlapRow_card_le N r i
  have htotal :
      (∑ i ∈ s, ∑ j ∈ s,
        ∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ) ≤
        (N : ℝ) * (2 * (r : ℝ)) * B ^ 2 := by
    calc
      _ ≤ ∑ i ∈ s, (2 * (r : ℝ)) * B ^ 2 :=
        Finset.sum_le_sum fun i hi => hrow i hi
      _ = (N : ℝ) * (2 * (r : ℝ)) * B ^ 2 := by
        simp [s, Finset.sum_const]
        ring
  have hsum :
      (∫ ω : ℕ → X,
        (∑ i ∈ s, centeredRelativeWindow P q y r F i ω) ^ 2 ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s,
        ∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ := by
    calc
      (∫ ω : ℕ → X,
        (∑ i ∈ s, centeredRelativeWindow P q y r F i ω) ^ 2 ∂μ) =
        (∫ ω : ℕ → X,
          ∑ i ∈ s, ∑ j ∈ s,
            centeredRelativeWindow P q y r F i ω *
              centeredRelativeWindow P q y r F j ω ∂μ) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω => by
            dsimp only
            rw [pow_two, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
      _ = ∑ i ∈ s, ∑ j ∈ s,
          ∫ ω : ℕ → X,
            centeredRelativeWindow P q y r F i ω *
              centeredRelativeWindow P q y r F j ω ∂μ := by
          rw [integral_finsetSum s
            (fun i hi => integrable_finsetSum s (fun j hj => hprodInt i j))]
          apply Finset.sum_congr rfl
          intro i hi
          exact integral_finsetSum s (fun j hj => hprodInt i j)
  calc
    (∫ ω : ℕ → X,
      (∑ i ∈ Finset.range N,
        centeredRelativeWindow P q y r F i ω) ^ 2 ∂
        (relativeBernoulliMeasure P q y)) =
      (∫ ω : ℕ → X,
        (∑ i ∈ s, centeredRelativeWindow P q y r F i ω) ^ 2 ∂μ) := by
          simp [μ, s]
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ∫ ω : ℕ → X,
          centeredRelativeWindow P q y r F i ω *
            centeredRelativeWindow P q y r F j ω ∂μ := hsum
    _ ≤ (N : ℝ) * (2 * (r : ℝ)) * B ^ 2 := htotal
    _ = C * (N : ℝ) := by dsimp [C]; ring

end Agafonov.Kamae1973
