/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.IntLaws
import LeanPool.FPPFluctuations.Lattice.Drop.Lower
import LeanPool.FPPFluctuations.Lattice.FKG
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.Urysohn

/-!
Positive association of compact-window events for weak limits of the natural strip epigraph laws.
The proof of intrinsic.tex, line 399, uses distances in the compactification to transfer
Harris–FKG to the limit. The hit and zero-window forms apply at lines 442 and 450.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

section DistanceTests

variable {X : Type*} [MetricSpace X]

/-- The minimum distance from the compact carrier to a test set. -/
private noncomputable def intTestDist (C : Set X) (K : NonemptyCompacts X) : ℝ :=
  sInf ((fun x => Metric.infDist x C) '' (K : Set X))

private theorem int_testDist_bddBelow (C : Set X) (K : NonemptyCompacts X) :
    BddBelow ((fun x => Metric.infDist x C) '' (K : Set X)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact Metric.infDist_nonneg

private theorem int_testDist_nonneg (C : Set X) (K : NonemptyCompacts X) :
    0 ≤ intTestDist C K := by
  apply le_csInf (K.nonempty.image _)
  rintro _ ⟨x, _, rfl⟩
  exact Metric.infDist_nonneg

private theorem int_testDist_le_infDist (C : Set X) {K : NonemptyCompacts X}
    {x : X} (hx : x ∈ (K : Set X)) :
    intTestDist C K ≤ Metric.infDist x C :=
  csInf_le (int_testDist_bddBelow C K) ⟨x, hx, rfl⟩

private theorem int_exists_infDist_eq_testDist (C : Set X) (K : NonemptyCompacts X) :
    ∃ x ∈ (K : Set X), Metric.infDist x C = intTestDist C K := by
  obtain ⟨x, hx, hmin⟩ :=
    K.isCompact.exists_isMinOn K.nonempty (Metric.continuous_infDist_pt (s := C)).continuousOn
  refine ⟨x, hx, le_antisymm ?_ (int_testDist_le_infDist C hx)⟩
  apply le_csInf (K.nonempty.image _)
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

private theorem int_testDist_le_of_subset (C : Set X) {K J : NonemptyCompacts X}
    (h : (J : Set X) ⊆ (K : Set X)) :
    intTestDist C K ≤ intTestDist C J := by
  obtain ⟨x, hx, heq⟩ := int_exists_infDist_eq_testDist C J
  exact (int_testDist_le_infDist C (h hx)).trans_eq heq

private theorem int_lipschitz_testDist (C : Set X) :
    LipschitzWith 1 (intTestDist C) := by
  apply LipschitzWith.of_le_add
  intro K J
  obtain ⟨x, hx, hxJ⟩ := int_exists_infDist_eq_testDist C J
  obtain ⟨y, hy, hyK⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
  have hd : Metric.infDist x (K : Set X) ≤ dist K J := by
    rw [NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hx
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        J.nonempty K.nonempty J.isCompact.isBounded K.isCompact.isBounded)
  calc
    intTestDist C K ≤ Metric.infDist y C := int_testDist_le_infDist C hy
    _ ≤ Metric.infDist x C + dist y x := Metric.infDist_le_infDist_add_dist
    _ ≤ intTestDist C J + dist K J := by
      rw [hxJ, dist_comm y x, ← hyK]
      exact add_le_add_right hd _

private theorem int_testDist_pos_iff (C : Set X) (hC : IsClosed C) (hne : C.Nonempty)
    (K : NonemptyCompacts X) :
    0 < intTestDist C K ↔ Disjoint (K : Set X) C := by
  constructor
  · intro hpos
    apply Set.disjoint_left.mpr
    intro x hx hxc
    have hle := int_testDist_le_infDist C hx
    rw [Metric.infDist_zero_of_mem hxc] at hle
    exact hpos.not_ge hle
  · intro hd
    obtain ⟨x, hx, heq⟩ := int_exists_infDist_eq_testDist C K
    rw [← heq]
    exact (hC.notMem_iff_infDist_pos hne).mp (fun hxc => Set.disjoint_left.mp hd hx hxc)

/-- The continuous test approaches the indicator of missing the compact set. -/
private noncomputable def intDistanceTest (C : Set X) (m : ℕ) (K : NonemptyCompacts X) : ℝ :=
  min 1 ((m : ℝ) * intTestDist C K)

private theorem int_continuous_distanceTest (C : Set X) (m : ℕ) :
    Continuous (intDistanceTest C m) :=
  continuous_const.min (continuous_const.mul (int_lipschitz_testDist C).continuous)

private theorem int_distanceTest_nonneg (C : Set X) (m : ℕ) (K : NonemptyCompacts X) :
    0 ≤ intDistanceTest C m K :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (int_testDist_nonneg C K))

private theorem int_distanceTest_le_one (C : Set X) (m : ℕ) (K : NonemptyCompacts X) :
    intDistanceTest C m K ≤ 1 :=
  min_le_left _ _

private theorem int_tendsto_distanceTest (C : Set X) (hC : IsClosed C) (hne : C.Nonempty)
    (K : NonemptyCompacts X) :
    Tendsto (fun m => intDistanceTest C m K) atTop
      (𝓝 ({J : NonemptyCompacts X | Disjoint (J : Set X) C}.indicator (fun _ => (1 : ℝ)) K)) := by
  classical
  by_cases hd : Disjoint (K : Set X) C
  · have hpos := (int_testDist_pos_iff C hC hne K).mpr hd
    rw [indicator_of_mem (show K ∈ {J : NonemptyCompacts X | Disjoint (J : Set X) C} from hd)]
    obtain ⟨M, hM⟩ := exists_nat_ge (1 / intTestDist C K)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with m hm
    have hle : 1 ≤ (m : ℝ) * intTestDist C K :=
      (div_le_iff₀ hpos).mp (hM.trans (Nat.cast_le.mpr hm))
    exact (min_eq_left hle).symm
  · have hzero : intTestDist C K = 0 := le_antisymm
      (le_of_not_gt (fun hp => hd ((int_testDist_pos_iff C hC hne K).mp hp)))
      (int_testDist_nonneg C K)
    rw [indicator_of_notMem
      (show K ∉ {J : NonemptyCompacts X | Disjoint (J : Set X) C} from hd)]
    simpa only [intDistanceTest, hzero, mul_zero, min_eq_right zero_le_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end DistanceTests

section IntegralLimits

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private theorem int_weak_integrals_tendsto {L : ProbabilityMeasure Ω}
    {Ldisc : ℕ → ProbabilityMeasure Ω} (hlim : Tendsto Ldisc atTop (𝓝 L))
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun j => ∫ x, f x ∂(Ldisc j : Measure Ω)) atTop
      (𝓝 (∫ x, f x ∂(L : Measure Ω))) := by
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf 1
      (fun x => (Real.norm_eq_abs _).trans_le (hb x)))

private theorem int_integrals_tendsto_measureReal (L : ProbabilityMeasure Ω)
    {A : Set Ω} (hA : MeasurableSet A) {f : ℕ → Ω → ℝ}
    (hf : ∀ m, Continuous (f m)) (hb : ∀ m x, |f m x| ≤ 1)
    (hlim : ∀ x, Tendsto (fun m => f m x) atTop (𝓝 (A.indicator (fun _ => 1) x))) :
    Tendsto (fun m => ∫ x, f m x ∂(L : Measure Ω)) atTop
      (𝓝 ((L : Measure Ω).real A)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := (L : Measure Ω)) (fun _ => 1)
    (fun m => (hf m).measurable.aestronglyMeasurable) (integrable_const 1)
    (fun m => ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb m x))
    (ae_of_all _ hlim)
  simpa only [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] using h

omit [TopologicalSpace Ω] [BorelSpace Ω] in
private theorem int_measureReal_mul_le_iff (L : ProbabilityMeasure Ω) (A B C : Set Ω) :
    (L : Measure Ω).real A * (L : Measure Ω).real B ≤ (L : Measure Ω).real C ↔
      (L : Measure Ω) A * (L : Measure Ω) B ≤ (L : Measure Ω) C := by
  let M := (L : Measure Ω)
  simpa only [Measure.real, ENNReal.toReal_mul] using
    (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (measure_ne_top M A) (measure_ne_top M B)) (measure_ne_top M C))

end IntegralLimits

/-- Raising the weights only removes points of the discrete epigraph. -/
private theorem int_naturalEpi_subset_of_le (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    (hq : 0 < scaleR μ n t) (N : ℕ) {ω ω' : Config 1} (h : ω ≤ ω') :
    (intNaturalEpi μ n t hq N ω' : Set (OnePoint (ℝ × ℝ × ℝ))) ⊆
      (intNaturalEpi μ n t hq N ω : Set (OnePoint (ℝ × ℝ × ℝ))) := by
  simp only [intNaturalEpi, int_gridEpi_carrier]
  apply insert_subset_insert
  apply image_mono
  rintro p ⟨i, j, hx, hy, hz, ht⟩
  exact ⟨i, j, hx, hy, hz, (drop_stripTime_mono h _ _ _).trans ht⟩

private theorem int_miss_iff_disjoint_image {U : Set (ℝ × ℝ × ℝ)} {K : intEpiSpace} :
    K ∈ intMiss U ↔ Disjoint (K : Set (OnePoint (ℝ × ℝ × ℝ)))
      (((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) '' U) := by
  rw [Set.disjoint_left]
  constructor
  · rintro h _ hp ⟨⟨x, y, z⟩, hu, rfl⟩
    exact h (x, y, z) hu hp
  · intro h p hp hr
    exact h hr ⟨p, hp, rfl⟩

private theorem int_miss_union (U V : Set (ℝ × ℝ × ℝ)) :
    intMiss (U ∪ V) = intMiss U ∩ intMiss V := by
  ext K
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hu, hv⟩ p (hp | hp)
    · exact hu p hp
    · exact hv p hp

private theorem int_miss_empty : intMiss ∅ = univ := by
  ext K
  exact ⟨fun _ => mem_univ _, fun _ _ hp => hp.elim⟩

/-- The compact-miss events of a weak limit of the natural strip laws are positively associated. -/
theorem int_limit_compact_misses_pos_assoc
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) :
    ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      (L : Measure intEpiSpace) (intMiss U) * (L : Measure intEpiSpace) (intMiss V) ≤
        (L : Measure intEpiSpace) (intMiss (U ∪ V)) := by
  classical
  intro U V hU hV
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp only [int_miss_empty, measure_univ, one_mul, empty_union, le_refl]
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp only [int_miss_empty, measure_univ, mul_one, union_empty, le_refl]
  let X := OnePoint (ℝ × ℝ × ℝ)
  let : MetricSpace X := metrizableSpaceMetric _
  let c : ℝ × ℝ × ℝ → X := (↑)
  let f (m : ℕ) := intDistanceTest (c '' U) m
  let g (m : ℕ) := intDistanceTest (c '' V) m
  let fg (m : ℕ) (K : intEpiSpace) := f m K * g m K
  have hf m : Continuous (f m) := int_continuous_distanceTest _ _
  have hg m : Continuous (g m) := int_continuous_distanceTest _ _
  have hfg m : Continuous (fg m) := (hf m).mul (hg m)
  have hfb m K : |f m K| ≤ 1 :=
    (abs_of_nonneg (int_distanceTest_nonneg _ _ _)).trans_le (int_distanceTest_le_one _ _ _)
  have hgb m K : |g m K| ≤ 1 :=
    (abs_of_nonneg (int_distanceTest_nonneg _ _ _)).trans_le (int_distanceTest_le_one _ _ _)
  have hfgb m K : |fg m K| ≤ 1 := by
    change |f m K * g m K| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (hfb m K) (hgb m K) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdisc (m j : ℕ) :
      (∫ K, f m K ∂(Ldisc j : Measure intEpiSpace)) *
        (∫ K, g m K ∂(Ldisc j : Measure intEpiSpace)) ≤
          ∫ K, fg m K ∂(Ldisc j : Measure intEpiSpace) := by
    let epi := intNaturalEpi μ (n j) (t j) (hq j) (N j)
    have hmeas : Measurable epi :=
      int_measurable_gridEpi μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 _
    have hmono (C : Set X) : Monotone (intDistanceTest C m ∘ epi) := by
      intro ω ω' hω
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
        (int_testDist_le_of_subset C (int_naturalEpi_subset_of_le μ (n j) (t j) (hq j) (N j) hω))
        (Nat.cast_nonneg _))
    rw [hmap j, integral_map hmeas.aemeasurable (hf m).measurable.aestronglyMeasurable,
      integral_map hmeas.aemeasurable (hg m).measurable.aestronglyMeasurable,
      integral_map hmeas.aemeasurable (hfg m).measurable.aestronglyMeasurable]
    exact integral_mul_integral_le_integral_mul_of_monotone hP (hmono _) (hmono _)
      ((hf m).measurable.comp hmeas) ((hg m).measurable.comp hmeas)
      (fun ω => hfb m (epi ω)) (fun ω => hgb m (epi ω))
  have htest (m : ℕ) :
      (∫ K, f m K ∂(L : Measure intEpiSpace)) *
        (∫ K, g m K ∂(L : Measure intEpiSpace)) ≤ ∫ K, fg m K ∂(L : Measure intEpiSpace) :=
    le_of_tendsto_of_tendsto
      ((int_weak_integrals_tendsto hlim (hf m) (hfb m)).mul
        (int_weak_integrals_tendsto hlim (hg m) (hgb m)))
      (int_weak_integrals_tendsto hlim (hfg m) (hfgb m))
      (Eventually.of_forall (hdisc m))
  have hpoint {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S) (hne : S.Nonempty)
      (K : intEpiSpace) :
      Tendsto (fun m => intDistanceTest (c '' S) m K) atTop
        (𝓝 ((intMiss S).indicator (fun _ => 1) K)) := by
    have heq : {J : intEpiSpace | Disjoint (J : Set X) (c '' S)} = intMiss S :=
      Set.ext fun _ => int_miss_iff_disjoint_image.symm
    rw [← heq]
    exact int_tendsto_distanceTest _ (hS.image OnePoint.continuous_coe).isClosed (hne.image _) K
  have hprod (K : intEpiSpace) :
      Tendsto (fun m => fg m K) atTop
        (𝓝 ((intMiss (U ∪ V)).indicator (fun _ => 1) K)) := by
    have h := (hpoint hU hUne K).mul (hpoint hV hVne K)
    rw [int_miss_union]
    convert h using 2
    by_cases hu : K ∈ intMiss U <;> by_cases hv : K ∈ intMiss V <;> simp [hu, hv]
  apply (int_measureReal_mul_le_iff L _ _ _).mp
  exact le_of_tendsto_of_tendsto
    ((int_integrals_tendsto_measureReal L (int_isOpen_miss hU).measurableSet hf hfb
      (hpoint hU hUne)).mul
      (int_integrals_tendsto_measureReal L (int_isOpen_miss hV).measurableSet hg hgb
        (hpoint hV hVne)))
    (int_integrals_tendsto_measureReal L (int_isOpen_miss (hU.union hV)).measurableSet
      hfg hfgb hprod)
    (Eventually.of_forall htest)

private def intZeroTestGraph (I Y : Set ℝ) (γ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, p.2, γ * (p.2 - p.1))) '' (I ×ˢ Y)

private theorem int_isCompact_zeroTestGraph {I Y : Set ℝ}
    (hI : IsCompact I) (hY : IsCompact Y) (γ : ℝ) : IsCompact (intZeroTestGraph I Y γ) :=
  (hI.prod hY).image
    (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const.mul (continuous_snd.sub continuous_fst))))

private theorem int_compl_miss_zeroTestGraph (I Y : Set ℝ) (γ : ℝ) :
    (intMiss (intZeroTestGraph I Y γ))ᶜ =
      {K : intEpiSpace | (intZeroProjection K Y γ ∩ I).Nonempty} := by
  ext K
  constructor
  · intro hm
    change ¬ (∀ p ∈ intZeroTestGraph I Y γ, ¬ intEpiReach K p.1 p.2.1 p.2.2) at hm
    push Not at hm
    obtain ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hr⟩ := hm
    exact ⟨x, ⟨y, hy, hr⟩, hx⟩
  · rintro ⟨x, ⟨y, hy, hr⟩, hx⟩ hm
    exact hm (x, y, γ * (y - x)) ⟨(x, y), ⟨hx, hy⟩, rfl⟩ hr

section LimitCorollaries

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L))

include hP hmap hlim

omit [IsProbabilityMeasure P] in
/-- The probability of missing all tests in a finite compact family is at least the product
of their individual miss probabilities. -/
theorem int_limit_finset_compact_misses_pos_assoc {ι : Type*} (s : Finset ι)
    (U : ι → Set (ℝ × ℝ × ℝ)) (hU : ∀ i ∈ s, IsCompact (U i)) :
    (∏ i ∈ s, (L : Measure intEpiSpace) (intMiss (U i))) ≤
      (L : Measure intEpiSpace) (intMiss (⋃ i ∈ (s : Set ι), U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [int_miss_empty]
  | insert i s hi ih =>
      have hUs : ∀ j ∈ s, IsCompact (U j) :=
        fun j hj => hU j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.coe_insert, Set.biUnion_insert]
      refine le_trans ?_
        (int_limit_compact_misses_pos_assoc F P hP μ n N t hq L Ldisc hmap hlim
          _ _ (hU i (Finset.mem_insert_self i s)) (s.isCompact_biUnion hUs))
      gcongr
      exact ih hUs

omit [IsProbabilityMeasure P] in
/-- The complements of compact-miss events are also positively associated. -/
theorem int_limit_compact_hits_pos_assoc
    (U V : Set (ℝ × ℝ × ℝ)) (hU : IsCompact U) (hV : IsCompact V) :
    (L : Measure intEpiSpace) (intMiss U)ᶜ * (L : Measure intEpiSpace) (intMiss V)ᶜ ≤
      (L : Measure intEpiSpace) ((intMiss U)ᶜ ∩ (intMiss V)ᶜ) := by
  let M := (L : Measure intEpiSpace)
  let A := intMiss U
  let B := intMiss V
  have hA : MeasurableSet A := (int_isOpen_miss hU).measurableSet
  have hB : MeasurableSet B := (int_isOpen_miss hV).measurableSet
  have hmiss : M A * M B ≤ M (A ∩ B) := by
    have h := int_limit_compact_misses_pos_assoc F P hP μ n N t hq L Ldisc hmap hlim U V hU hV
    rwa [int_miss_union] at h
  have hprod := (int_measureReal_mul_le_iff L A B (A ∩ B)).mpr hmiss
  have hsum : M.real (A ∪ B) + M.real (A ∩ B) = M.real A + M.real B :=
    measureReal_union_add_inter hB
  apply (int_measureReal_mul_le_iff L _ _ _).mp
  change M.real Aᶜ * M.real Bᶜ ≤ M.real (Aᶜ ∩ Bᶜ)
  rw [← compl_union, measureReal_compl (hA.union hB),
    measureReal_compl hA, measureReal_compl hB, probReal_univ]
  nlinarith only [hprod, hsum]

omit [IsProbabilityMeasure P] in
/-- Compact windows of the tilted zero projection have positively associated hit events. -/
theorem int_limit_zero_window_hits_pos_assoc
    (I J Y Z : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hY : IsCompact Y) (hZ : IsCompact Z) (γ : ℝ) :
    let A := {K : intEpiSpace | (intZeroProjection K Y γ ∩ I).Nonempty}
    let B := {K : intEpiSpace | (intZeroProjection K Z γ ∩ J).Nonempty}
    (L : Measure intEpiSpace) A * (L : Measure intEpiSpace) B ≤
      (L : Measure intEpiSpace) (A ∩ B) := by
  dsimp only
  rw [← int_compl_miss_zeroTestGraph I Y γ, ← int_compl_miss_zeroTestGraph J Z γ]
  exact int_limit_compact_hits_pos_assoc F P hP μ n N t hq L Ldisc hmap hlim _ _
    (int_isCompact_zeroTestGraph hI hY γ) (int_isCompact_zeroTestGraph hJ hZ γ)

omit [IsProbabilityMeasure P] in
/-- Compact windows of the tilted zero projection have positively associated miss events. -/
theorem int_limit_zero_window_misses_pos_assoc
    (I J Y Z : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hY : IsCompact Y) (hZ : IsCompact Z) (γ : ℝ) :
    let A := {K : intEpiSpace | (intZeroProjection K Y γ ∩ I).Nonempty}
    let B := {K : intEpiSpace | (intZeroProjection K Z γ ∩ J).Nonempty}
    (L : Measure intEpiSpace) Aᶜ * (L : Measure intEpiSpace) Bᶜ ≤
      (L : Measure intEpiSpace) (Aᶜ ∩ Bᶜ) := by
  dsimp only
  rw [← int_compl_miss_zeroTestGraph I Y γ, ← int_compl_miss_zeroTestGraph J Z γ,
    compl_compl, compl_compl, ← int_miss_union]
  exact int_limit_compact_misses_pos_assoc F P hP μ n N t hq L Ldisc hmap hlim _ _
    (int_isCompact_zeroTestGraph hI hY γ) (int_isCompact_zeroTestGraph hJ hZ γ)

end LimitCorollaries

end FPPLattice
