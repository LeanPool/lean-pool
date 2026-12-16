/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Independence in the limit array

Finite products of marginal laws commute with weak limits. For the sub-arrays of
Lemma `arr`, finite rational evaluations suffice to test independence.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal BigOperators

namespace FPPFluctuations.Arr

private theorem arr_iIndepFun_of_law_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {E : Fin n → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, PseudoMetrizableSpace (E i)] {f : ℕ → ∀ i, Ω → E i} {g : ∀ i, Ω → E i}
    {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hf : ∀ k i, AEMeasurable (f k i) (ν k : Measure Ω))
    (hg : ∀ i, AEMeasurable (g i) (μ : Measure Ω))
    (hjoint : Tendsto (fun k ↦ (ν k).map (fun ω i ↦ f k i ω)) atTop
      (𝓝 (μ.map (fun ω i ↦ g i ω))))
    (hmarg : ∀ i, Tendsto (fun k ↦ (ν k).map (f k i)) atTop (𝓝 (μ.map (g i))))
    (hind : ∀ᶠ k in atTop, iIndepFun (f k) (ν k : Measure Ω)) :
    iIndepFun g (μ : Measure Ω) := by
  have hmarg' : Tendsto (fun k i ↦ (ν k).map (f k i)) atTop
      (𝓝 (fun i ↦ μ.map (g i))) := tendsto_pi_nhds.2 hmarg
  have hpi : Tendsto (fun k ↦ ProbabilityMeasure.pi (fun i ↦ (ν k).map (f k i))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i ↦ μ.map (g i)))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hmarg'
  have heq : (fun k ↦ (ν k).map (fun ω i ↦ f k i ω)) =ᶠ[atTop]
      (fun k ↦ ProbabilityMeasure.pi (fun i ↦ (ν k).map (f k i))) := by
    filter_upwards [hind] with k hk
    exact ProbabilityMeasure.toMeasure_injective
      ((iIndepFun_iff_map_fun_eq_pi_map (hf k)).mp hk)
  exact (iIndepFun_iff_map_fun_eq_pi_map hg).mpr
    (congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique_of_eventuallyEq hjoint hpi heq))

/-- Independence passes to weak limits (continuity of `ProbabilityMeasure.map` and of
`ProbabilityMeasure.pi`; `ProbabilityMeasure (Π i, E i)` is Hausdorff). -/
theorem iIndepFun_of_tendsto {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} {E : Fin n → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, PseudoMetrizableSpace (E i)] {f : ∀ i, Ω → E i}
    (hf : ∀ i, Continuous (f i)) {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hν : Tendsto ν atTop (𝓝 μ)) (h : ∀ᶠ k in atTop, iIndepFun f (ν k : Measure Ω)) :
    iIndepFun f (μ : Measure Ω) :=
  arr_iIndepFun_of_law_tendsto (fun _ i ↦ (hf i).measurable.aemeasurable)
    (fun i ↦ (hf i).measurable.aemeasurable)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν (continuous_pi hf))
    (fun i ↦ ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν (hf i)) h

private theorem arr_tendstoInMeasure_pi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {E : Fin n → Type*} [∀ i, PseudoMetricSpace (E i)]
    {f : ℕ → ∀ i, Ω → E i} {g : ∀ i, Ω → E i}
    (hlim : ∀ i, TendstoInMeasure μ (fun k => f k i) atTop (g i)) :
    TendstoInMeasure μ (fun k ω i ↦ f k i ω) atTop (fun ω i ↦ g i ω) := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε ↦ ?_
  have hsum : Tendsto (fun k ↦ ∑ i, μ {ω | ε ≤ dist (f k i ω) (g i ω)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ tendstoInMeasure_iff_dist.1 (hlim i) ε hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro k
  calc
    _ ≤ μ (⋃ i, {ω | ε ≤ dist (f k i ω) (g i ω)}) := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      by_contra! hsmall
      exact (not_lt_of_ge hω) ((dist_pi_lt_iff hε).2 hsmall)
    _ ≤ _ := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := μ) fun i ↦ {ω | ε ≤ dist (f k i ω) (g i ω)})

/-- Independence passes to limits in probability (touching intervals, l.286). -/
theorem iIndepFun_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {E : Fin n → Type*} [∀ i, PseudoMetricSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    {f : ℕ → ∀ i, Ω → E i} {g : ∀ i, Ω → E i} (hf : ∀ k i, AEMeasurable (f k i) μ)
    (hg : ∀ i, AEMeasurable (g i) μ)
    (hlim : ∀ i, TendstoInMeasure μ (fun k => f k i) atTop (g i))
    (hind : ∀ k, iIndepFun (f k) μ) : iIndepFun g μ := by
  let m : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  have hjoint := (arr_tendstoInMeasure_pi μ hlim).tendstoInDistribution
    (fun k ↦ AEMeasurable.of_eval (hf k))
  exact arr_iIndepFun_of_law_tendsto (ν := fun _ ↦ m) (μ := m) hf hg hjoint.tendsto
    (fun i ↦ ((hlim i).tendstoInDistribution (fun k ↦ hf k i)).tendsto)
    (Eventually.of_forall hind)

private theorem arr_measurableEmbedding_ratEval (S : Set TimePair) :
    MeasurableEmbedding (fun (ζ : S → FieldMap) (q : S × (ℚ × ℚ)) ↦
      ζ q.1 ((q.2.1 : ℝ), (q.2.2 : ℝ))) := by
  let : IsCompletelyMetrizableSpace (S → FieldMap) := IsCompletelyMetrizableSpace.pi_countable
  refine Continuous.measurableEmbedding (continuous_pi fun q ↦
    (continuous_eval_const ((q.2.1 : ℝ), (q.2.2 : ℝ))).comp (continuous_apply q.1)) ?_
  intro ζ ξ heq
  funext p
  apply ContinuousMap.ext
  let ratPoint : ℚ × ℚ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), (q.2 : ℝ))
  have hdense : DenseRange ratPoint :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have hfields := Continuous.ext_on hdense (ζ p).continuous (ξ p).continuous
    (show Set.EqOn (ζ p) (ξ p) (Set.range ratPoint) from by
      rintro _ ⟨q, rfl⟩
      exact congrFun heq (p, q))
  exact congrFun hfields

/-- Independence of sub-arrays from independence of all finite families of rational evaluations
(the Borel σ-algebra of `C(ℝ × ℝ, ℝ)` is generated by rational evaluations; π-systems). -/
theorem iIndepFun_restrict_of_finite (μ : Measure FieldArray) {n : ℕ}
    (S : Fin n → Set TimePair)
    (h : ∀ F : ∀ i, Finset (S i × (ℚ × ℚ)),
      iIndepFun (fun i (ζ : FieldArray) (q : F i) =>
        ζ (q : S i × (ℚ × ℚ)).1 (((q : S i × (ℚ × ℚ)).2.1 : ℝ), ((q : S i × (ℚ × ℚ)).2.2 : ℝ))) μ) :
    iIndepFun (fun i (ζ : FieldArray) (p : S i) => ζ p) μ := by
  classical
  let X (i : Fin n) (q : S i × (ℚ × ℚ)) (ζ : FieldArray) : ℝ :=
    ζ q.1 ((q.2.1 : ℝ), (q.2.2 : ℝ))
  have hind : iIndepFun (fun i ζ q ↦ X i q ζ) μ := by
    refine iIndepFun.iIndepFun_process (fun i q ↦ ?_) fun I J ↦ ?_
    · exact (continuous_eval_const ((q.2.1 : ℝ), (q.2.2 : ℝ))).measurable.comp
        (measurable_pi_apply (q.1 : TimePair))
    · let F (i : Fin n) : Finset (S i × (ℚ × ℚ)) := if hi : i ∈ I then J ⟨i, hi⟩ else ∅
      have hsub := (h F).precomp (Subtype.val_injective : Function.Injective ((↑) : I → Fin n))
      have hF (i : I) : F i = J i := dite_eq_left i.property
      let intoF (i : I) (q : J i) : F i := ⟨q, (hF i).symm ▸ q.property⟩
      exact hsub.comp (fun i (v : F i → ℝ) q ↦ v (intoF i q))
        (fun i ↦ measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (intoF i q))
  have hrecover := hind.comp (fun i ↦ (arr_measurableEmbedding_ratEval (S i)).invFun)
    (fun i ↦ (arr_measurableEmbedding_ratEval (S i)).measurable_invFun)
  convert hrecover using 1
  funext i ζ
  exact ((arr_measurableEmbedding_ratEval (S i)).leftInverse_invFun (fun p ↦ ζ p)).symm

end FPPFluctuations.Arr
