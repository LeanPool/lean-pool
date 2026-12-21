/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Metrizable.Basic

/-! # Countable box joint tightness -/

@[expose] public section

/-! Countable joint tightness for the compact-box path laws in DOV §11. -/

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology

/-- The countable-coordinate version of
`PathLaws.WholeLine.isTightMeasureSet_finite_profiles_of_marginals_provider`:
tight marginals imply tightness of the joint laws. -/
theorem isTightMeasureSet_countable_pi_of_marginals
    {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (S : Set (ProbabilityMeasure (∀ i, E i)))
    (h : ∀ i, IsTightMeasureSet
      ((fun P : ProbabilityMeasure (∀ i, E i) =>
        (P.map (fun f => f i)).toMeasure) '' S)) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure (∀ i, E i) => P.toMeasure) '' S) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Allocate a summable budget to the coordinates.
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have hex : ∀ i, ∃ K : Set (E i), IsCompact K ∧
      ∀ P ∈ S, ((P.map (fun f => f i)).toMeasure) Kᶜ ≤ δ i := by
    intro i
    obtain ⟨K, hK, hb⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (δ i) (hδ i)
    exact ⟨K, hK, fun P hP => hb _ ⟨P, hP, rfl⟩⟩
  choose K hK hb using hex
  -- The compact product controls the original joint measures by a union bound.
  refine ⟨{f | ∀ i, f i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  have hcover : {f : ∀ i, E i | ∀ i, f i ∈ K i}ᶜ =
      ⋃ i, (fun f : ∀ i, E i => f i) ⁻¹' (K i)ᶜ := by
    ext f
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage]
  rw [hcover]
  calc
    P.toMeasure (⋃ i, (fun f : ∀ i, E i => f i) ⁻¹' (K i)ᶜ) ≤
        ∑' i, P.toMeasure ((fun f : ∀ i, E i => f i) ⁻¹' (K i)ᶜ) :=
      measure_iUnion_le _
    _ ≤ ∑' i, δ i := tsum_le_tsum fun i => by
      rw [← Measure.map_apply (measurable_pi_apply i) (hK i).measurableSet.compl]
      exact hb i P hP
    _ ≤ ε := hsum.le

/-- Prokhorov's subsequence conclusion for countably many dependent coordinates,
using `isTightMeasureSet_countable_pi_of_marginals` and
`MeasureTheory.isCompact_closure_of_isTightMeasureSet`. -/
theorem exists_subseq_tendsto_of_countable_marginals
    {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (P : ℕ → ProbabilityMeasure (∀ i, E i))
    (h : ∀ i, IsTightMeasureSet
      (range (fun n => ((P n).map (fun f => f i)).toMeasure))) :
    ∃ Q : ProbabilityMeasure (∀ i, E i), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => P (φ n)) atTop (𝓝 Q) := by
  -- Tight marginals give tightness of the joint family.
  have ht := isTightMeasureSet_countable_pi_of_marginals E (range P) (by
    intro i
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using h i)
  -- Prokhorov compactness yields one subsequence in the weak topology.
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨Q, φ, hφ, hQ⟩

end PathLaws

end
