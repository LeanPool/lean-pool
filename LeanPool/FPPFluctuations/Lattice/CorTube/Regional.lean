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
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
import LeanPool.FPPFluctuations.Lattice.CorTube.WeakBK
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Local weak path events in a finite chart box, with translation invariance and disjoint
occurrence.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

/-- A cheap occurrence of a segment of displacement `u` in the box centered at `x`. -/
def corTubeSegment (k : ℤ) (m : ℕ) (x u : Vertex 1) (t : ℝ) : Set (Config 1) :=
  corCheapPath (corInternalEdges (corBox k x m)) x (x + u) t

theorem measurableSet_corTubeSegment (k : ℤ) (m : ℕ) (x u : Vertex 1) (t : ℝ) :
    MeasurableSet (corTubeSegment k m x u t) :=
  measurableSet_corCheapPath _ _ _ _

theorem isLowerSet_corTubeSegment (k : ℤ) (m : ℕ) (x u : Vertex 1) (t : ℝ) :
    IsLowerSet (corTubeSegment k m x u t) :=
  fun _ _ h hω => mem_corCheapPath_of_le (fun e _ => h e) hω

private theorem corTube_mem_edge_of_walkIn {B : Set (Vertex 1)} {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn (corInternalEdges B) γ)
    {e : Edge 1} (he : e ∈ walkEdges γ) : e ∈ corInternalEdges B := by
  rw [mem_walkEdges, Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  exact hedge ▸ hγ d hd

private theorem corTube_support_subset_of_walkIn {B : Set (Vertex 1)} {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn (corInternalEdges B) γ)
    (hu : u ∈ B) : ∀ w ∈ γ.support, w ∈ B := by
  intro w hw
  by_cases hn : γ.Nil
  · cases γ with
    | nil =>
      have hw' : w = u := List.mem_singleton.mp hw
      exact hw' ▸ hu
    | cons adj p => simp at hn
  · obtain ⟨e, he, hwe⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil hn |>.mp hw
    have he' : e ∈ (latticeGraph 1).edgeSet := γ.edges_subset_edgeSet he
    exact corTube_mem_edge_of_walkIn hγ (e := ⟨e, he'⟩) (mem_walkEdges.mpr he) w hwe

private theorem corTube_segment_translate (k : ℤ) (m : ℕ) (x u : Vertex 1)
    (t : ℝ) : translate x ⁻¹' corTubeSegment k m 0 u t = corTubeSegment k m x u t := by
  ext ω
  simp only [mem_preimage, corTubeSegment, zero_add]
  constructor
  · rintro ⟨γ, hγ, hA, hc⟩
    let p := γ.map (latticeShift x).toHom
    have hx : latticeShift x 0 = x := zero_add x
    have hu : latticeShift x u = x + u := add_comm u x
    refine ⟨p.copy hx hu, ?_, ?_, ?_⟩
    · apply (p.isPath_copy hx hu).mpr
      exact hγ.map (f := (latticeShift x).toHom) (latticeShift x).injective
    · apply corTube_walkIn_of_support_subset
      intro w hw
      rw [Walk.support_copy] at hw
      change w ∈ (γ.map (latticeShift x).toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      have hy' := corTube_support_subset_of_walkIn hA (by simp [corBox, corRadius, corColumn]) y hy
      simpa [corBox] using hy'
    · simpa only [Infra.Geodesics.walkCost_copy, p, walkCost_map_latticeShift] using hc
  · rintro ⟨p, hp, hA, hc⟩
    let e := walkShiftEquiv x 0 u
    have hx : latticeShift x 0 = x := zero_add x
    have hu : latticeShift x u = x + u := add_comm u x
    let γ := e.symm (p.copy hx.symm hu.symm)
    have hmap : γ.map (latticeShift x).toHom = p.copy hx.symm hu.symm :=
      e.apply_symm_apply _
    refine ⟨γ, ?_, ?_, ?_⟩
    · apply Walk.IsPath.of_map (f := (latticeShift x).toHom)
      rw [hmap, Walk.isPath_copy]
      exact hp
    · apply corTube_walkIn_of_support_subset
      intro w hw
      have hw' : w + x ∈ p.support := by
        have hh : w + x ∈ γ.support.map (latticeShift x).toHom :=
          List.mem_map.mpr ⟨w, hw, rfl⟩
        rwa [← Walk.support_map, hmap, Walk.support_copy] at hh
      have hx' : x ∈ corBox k x m := by simp [corBox, corRadius, corColumn]
      have h := corTube_support_subset_of_walkIn hA hx' (w + x) hw'
      simpa [corBox] using h
    · rw [← walkCost_map_latticeShift, hmap, Infra.Geodesics.walkCost_copy]
      exact hc

theorem measure_corTubeSegment_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (k : ℤ) (m : ℕ) (x u : Vertex 1) (t : ℝ) :
    P (corTubeSegment k m x u t) = P (corTubeSegment k m 0 u t) := by
  rw [← corTube_segment_translate]
  exact (IsIIDWeights.measurePreserving_translate hP x).measure_preimage
    (measurableSet_corTubeSegment k m 0 u t).nullMeasurableSet

private noncomputable def corTubeSegmentFamily (k : ℤ) (m : ℕ) (x u : Vertex 1) :
    Finset (Finset (Edge 1)) := by
  classical
  exact ((corInternalEdges_finite (corBox_finite k x m)).toFinset.powerset).filter fun S =>
    ∃ γ : (latticeGraph 1).Walk x (x + u), γ.IsPath ∧
      corWalkIn (corInternalEdges (corBox k x m)) γ ∧ walkEdges γ = S

private theorem corTube_memSegmentFamily {k : ℤ} {m : ℕ} {x u : Vertex 1}
    (γ : (latticeGraph 1).Walk x (x + u)) (hγ : γ.IsPath)
    (hA : corWalkIn (corInternalEdges (corBox k x m)) γ) :
    walkEdges γ ∈ corTubeSegmentFamily k m x u := by
  classical
  simp only [corTubeSegmentFamily, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun _ he => (Set.Finite.mem_toFinset _).mpr (corTube_mem_edge_of_walkIn hA he), ⟨γ, hγ,
    hA, rfl⟩⟩

private theorem corTube_weakWitness_eq_segment (k : ℤ) (m : ℕ) (x u : Vertex 1) (t : ℝ) :
    corTubeWeakWitness (corTubeSegmentFamily k m x u) t = corTubeSegment k m x u t := by
  ext ω
  constructor
  · rintro ⟨S, hS, hc⟩
    classical
    unfold corTubeSegmentFamily at hS
    obtain ⟨γ, hγ, hA, rfl⟩ := (Finset.mem_filter.mp hS).2
    exact ⟨γ, hγ, hA, (sum_walkEdges hγ.isTrail.edges_nodup ω).symm.le.trans hc⟩
  · rintro ⟨γ, hγ, hA, hc⟩
    exact ⟨walkEdges γ, corTube_memSegmentFamily γ hγ hA,
      (sum_walkEdges hγ.isTrail.edges_nodup ω).le.trans hc⟩

/-- BK applied to the eligible edge sets before translating the regional probabilities. -/
theorem measure_corTube_segment_disjoint_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (k : ℤ) (m : ℕ) {q : ℕ} (x u : Fin q → Vertex 1) (t : Fin q → ℝ) :
    P {ω | ∃ γ : (i : Fin q) → (latticeGraph 1).Walk (x i) (x i + u i),
      Pairwise (fun i j => List.Disjoint (γ i).edges (γ j).edges) ∧
      ∀ i, (γ i).IsPath ∧ corWalkIn (corInternalEdges (corBox k (x i) m)) (γ i) ∧
        (walkCost ω (γ i) : ℝ) ≤ t i} ≤
      ∏ i, P (corTubeSegment k m 0 (u i) (t i)) := by
  let T (i : Fin q) := corTubeSegmentFamily k m (x i) (u i)
  have h := measure_corTubeDisjointWeakWitness_le hP T t
  simp_rw [T, corTube_weakWitness_eq_segment, measure_corTubeSegment_translate hP] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨γ, hd, hγ⟩
  refine ⟨fun i => walkEdges (γ i),
    fun i => corTube_memSegmentFamily _ (hγ i).1 (hγ i).2.1, ?_, fun i => ?_⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun e hi hj =>
      hd hij (mem_walkEdges.mp hi) (mem_walkEdges.mp hj)
  · rw [sum_walkEdges (hγ i).1.isTrail.edges_nodup]
    exact (hγ i).2.2

/-- Harris allows overlapping regional boxes when concatenating path events. -/
theorem measure_corTube_cheapPath_append {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B D : Set (Edge 1)} (hA : A ⊆ D) (hB : B ⊆ D)
    (u v w : Vertex 1) (s t : ℝ) :
    P (corCheapPath A u v s) * P (corCheapPath B v w t) ≤
      P (corCheapPath D u w (s + t)) := by
  apply (measure_mul_measure_le_measure_inter_of_isLowerSet hP
    (fun _ _ h hω => mem_corCheapPath_of_le (fun e _ => h e) hω)
    (fun _ _ h hω => mem_corCheapPath_of_le (fun e _ => h e) hω)
    (measurableSet_corCheapPath A u v s) (measurableSet_corCheapPath B v w t)).trans
  apply measure_mono
  rintro ω ⟨⟨p, _, hp, hpc⟩, ⟨q, _, hq, hqc⟩⟩
  let r := p.append q
  have hr : corWalkIn D r := (hp.mono hA).append (hq.mono hB)
  refine ⟨r.bypass, r.bypass_isPath, hr.bypass, ?_⟩
  have h := NNReal.coe_le_coe.mpr (walkCost_bypass_le ω r)
  apply h.trans
  simpa only [r, walkCost_append, NNReal.coe_add] using add_le_add hpc hqc

end FPPLattice
