/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith

/-! Saving events and disjoint occurrence in the approach band (pl:3875–3896). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

/-- Some layered segment contained in the given region saves at least `h`. -/
@[expose] def segmentSavingEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ)
    (R : Set (Vertex 1)) (h : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
    IsSegmentIn L i j R π ∧ h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π}

/-- Two edge-disjoint layered segments contained in the given region both save at least `h`. -/
@[expose] def disjointSegmentSavingEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ)
    (R : Set (Vertex 1)) (h : ℝ) : Set (Config 1) :=
  {ω | ∃ (u v u' v' : Vertex 1) (π : (latticeGraph 1).Walk u v)
      (π' : (latticeGraph 1).Walk u' v'),
    IsSegmentIn L i j R π ∧ IsSegmentIn L i j R π' ∧
    Disjoint (walkEdgeSet π) (walkEdgeSet π') ∧
    h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
    h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π'}

theorem segmentSavingEvent_subset {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i j : ℤ}
    {R S : Set (Vertex 1)} {a b : ℝ} (hRS : R ⊆ S) (hab : a ≤ b) :
    segmentSavingEvent μ t L i j R b ⊆ segmentSavingEvent μ t L i j S a := by
  rintro ω ⟨u, v, p, ⟨hp, hR⟩, hc⟩
  exact ⟨u, v, p, ⟨hp, fun z hz => hRS (hR z hz)⟩, hab.trans hc⟩

theorem measurableSet_segmentSavingEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i j : ℤ)
    (R : Set (Vertex 1)) (h : ℝ) : MeasurableSet (segmentSavingEvent μ t L i j R h) := by
  unfold segmentSavingEvent
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun p => ?_
  have hm : MeasurableSet {ω | h ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω p} :=
    measurableSet_le measurable_const ((measurable_walkCost p).coe_nnreal_real.sub_const _).neg
  by_cases hp : IsSegmentIn L i j R p
  · simpa only [hp, true_and] using hm
  · simp only [hp, false_and, Set.ofPred_false, MeasurableSet.empty]

private theorem rate_segment_bypass {L : ℕ} {i j : ℤ} {R : Set (Vertex 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsSegmentIn L i j R p) :
    IsSegmentIn L i j R p.bypass := by
  have hs := p.darts_bypass_sublist_darts
  exact ⟨⟨fun d hd => hp.1.1 d (hs.subset hd), hp.1.2.sublist (hs.map _)⟩,
    fun z hz => hp.2 z (p.support_bypass_subset_support hz)⟩

private theorem rate_bypass_finset_subset {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {e : Edge 1} (he : e ∈ walkEdgeFinset p.bypass) : e ∈ walkEdgeSet p := by
  apply p.edges_bypass_subset_edges
  rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  rw [Walk.edges_eq_map_darts]
  exact List.mem_map_of_mem hd

/-- BK at a strictly smaller saving threshold. The gap permits the strict cheap-witness
inequality to be used directly, including for atomic laws. -/
theorem measure_disjointSegmentSavingEvent_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (i j : ℤ) (R : Set (Vertex 1)) {a b : ℝ} (hab : a < b) :
    P (disjointSegmentSavingEvent μ t L i j R b) ≤ (P (segmentSavingEvent μ t L i j R a)) ^ 2 := by
  let d := deriv (slopeCost μ) t
  let W : Set (Finset (Edge 1) × ℝ) :=
    {s | ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      IsSegmentIn L i j R p ∧ p.IsPath ∧
      s = (walkEdgeFinset p, tangentLine μ t d (v - u) - a)}
  have hW : witnessEvent W ⊆ segmentSavingEvent μ t L i j R a := by
    rintro ω ⟨_, ⟨u, v, p, hp, hpath, rfl⟩, hcost⟩
    rw [← walkCost_eq_sum_walkEdgeFinset ω p hpath] at hcost
    refine ⟨u, v, p, hp, ?_⟩
    unfold reducedCost
    linarith only [hcost]
  have hwitness (ω : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : IsSegmentIn L i j R p) (hc : b ≤ -reducedCost μ t d ω p) :
      let s := (walkEdgeFinset p.bypass, tangentLine μ t d (v - u) - a)
      s ∈ W ∧ ∑ e ∈ s.1, (ω e : ℝ) < s.2 := by
    dsimp only
    refine ⟨⟨u, v, p.bypass, rate_segment_bypass hp, p.bypass_isPath, rfl⟩, ?_⟩
    rw [← walkCost_eq_sum_walkEdgeFinset ω p.bypass p.bypass_isPath]
    have hbp : (walkCost ω p.bypass : ℝ) ≤ walkCost ω p :=
      NNReal.coe_le_coe.mpr (walkCost_bypass_le ω p)
    unfold reducedCost at hc
    linarith only [hab, hc, hbp]
  have hsub : disjointSegmentSavingEvent μ t L i j R b ⊆
      disjointWitnessEvent (fun _ : Fin 2 => W) := by
    rintro ω ⟨u, v, u', v', p, q, hp, hq, hd, hpc, hqc⟩
    let s := (walkEdgeFinset p.bypass, tangentLine μ t d (v - u) - a)
    let r := (walkEdgeFinset q.bypass, tangentLine μ t d (v' - u') - a)
    have hs := hwitness ω p hp hpc
    have hr := hwitness ω q hq hqc
    have hsr : Disjoint s.1 r.1 := Finset.disjoint_left.mpr fun e he hf =>
      Set.disjoint_left.mp hd (rate_bypass_finset_subset p he) (rate_bypass_finset_subset q hf)
    let w : Fin 2 → Finset (Edge 1) × ℝ := ![s, r]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hs.1
      · exact hr.1
    · intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact hsr
      · exact hsr.symm
      · exact (hkl rfl).elim
    · intro k
      fin_cases k
      · exact hs.2
      · exact hr.2
  calc P (disjointSegmentSavingEvent μ t L i j R b)
    _ ≤ P (disjointWitnessEvent (fun _ : Fin 2 => W)) := measure_mono hsub
    _ ≤ ∏ _k : Fin 2, P (witnessEvent W) := measure_disjointWitnessEvent_le hP _
    _ = (P (witnessEvent W)) ^ 2 := by rw [Fin.prod_univ_two, pow_two]
    _ ≤ _ := pow_le_pow_left' (measure_mono hW) 2

end FPPCurvature
