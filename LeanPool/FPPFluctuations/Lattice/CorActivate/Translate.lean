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
import LeanPool.FPPFluctuations.Lattice.CorActivate.Walk
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Translating the fast crossing and the disjoint pair bound to the refill box. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem corActivate_measure_fast_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (a z : Vertex 1)
    {k : ℤ} {h : ℝ} (hzero : 0 ∈ corTube k z h) (cost : ℝ) :
    P (corCheapPath (corInternalEdges (corTube k z h)) 0 z cost) ≤
      P (corCheapPath (corInternalEdges {v | v - a ∈ corTube k z h}) a (z + a) cost) := by
  let E := corCheapPath (corInternalEdges (corTube k z h)) 0 z cost
  change P E ≤ _
  rw [← (IsIIDWeights.measurePreserving_translate hP a).measure_preimage
    (s := E) (measurableSet_corCheapPath ..).nullMeasurableSet]
  apply measure_mono
  intro ω hω
  obtain ⟨γ, hγ, hA, hc⟩ : translate a ω ∈ E := hω
  let δ := γ.map (latticeShift a).toHom
  have ha : latticeShift a 0 = a := zero_add _
  have hz : latticeShift a z = z + a := rfl
  refine ⟨δ.copy ha hz, (δ.isPath_copy ha hz).mpr
    (hγ.map (latticeShift a).injective), ?_, ?_⟩
  · apply corTube_walkIn_of_support_subset
    intro w hw
    rw [δ.support_copy ha hz] at hw
    change w ∈ (γ.map (latticeShift a).toHom).support at hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have H := corActivate_support_of_walkIn subset_rfl hA hzero hv
    change v + a - a ∈ corTube k z h
    simpa only [add_sub_cancel_right] using H
  · rw [Infra.Geodesics.walkCost_copy ω δ ha hz]
    rw [show walkCost ω δ = walkCost (translate a ω) γ from walkCost_map_latticeShift a ω γ]
    exact hc

theorem corActivate_measure_pair_translate {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (a z : Vertex 1) (k : ℤ) (h cost : ℝ) (A : Set (Edge 1)) :
    P (corCheapPair μ A {v | v - a ∈ corTube k z h} cost) ≤
      P (corCheapPair μ univ (corTube k z h) cost) := by
  let E := corCheapPair μ univ (corTube k z h) cost
  change _ ≤ P E
  rw [← (IsIIDWeights.measurePreserving_translate hP a).measure_preimage
    (s := E) (measurableSet_corCheapPair ..).nullMeasurableSet]
  apply measure_mono
  rintro ω ⟨u, v, w, t, γ, δ, hγ, hδ, _, _, hdis, hγcost, hδcost⟩
  let pull (u : {v | v - a ∈ corTube k z h}) : corTube k z h := ⟨u.1 - a, u.2⟩
  have hback (u : {v | v - a ∈ corTube k z h}) : latticeShift a (pull u).1 = u.1 :=
    sub_add_cancel _ _
  let pre (u v : {v | v - a ∈ corTube k z h}) (p : (latticeGraph 1).Walk u.1 v.1) :=
    (walkShiftEquiv a (pull u).1 (pull v).1).symm (p.copy (hback u).symm (hback v).symm)
  have hmap (u v : {v | v - a ∈ corTube k z h}) (p : (latticeGraph 1).Walk u.1 v.1) :
      (pre u v p).map (latticeShift a).toHom = p.copy (hback u).symm (hback v).symm :=
    (walkShiftEquiv a (pull u).1 (pull v).1).apply_symm_apply _
  have hp (u v : {v | v - a ∈ corTube k z h}) {p : (latticeGraph 1).Walk u.1 v.1}
      (hpath : p.IsPath) : (pre u v p).IsPath := by
    apply Walk.IsPath.of_map (f := (latticeShift a).toHom)
    rw [hmap, Walk.isPath_copy]
    exact hpath
  have hc (u v : {v | v - a ∈ corTube k z h}) {p : (latticeGraph 1).Walk u.1 v.1}
      (h : (walkCost ω p : ℝ) ≤ μ.1 (point (v.1 - u.1)) - cost) :
      (walkCost (translate a ω) (pre u v p) : ℝ) ≤
        μ.1 (point ((pull v).1 - (pull u).1)) - cost := by
    rw [← walkCost_map_latticeShift, hmap, Infra.Geodesics.walkCost_copy]
    change _ ≤ μ.1 (point ((v.1 - a) - (u.1 - a))) - cost
    rwa [sub_sub_sub_cancel_right]
  change translate a ω ∈ E
  refine ⟨pull u, pull v, pull w, pull t, pre u v γ, pre w t δ, hp u v hγ, hp w t hδ,
    (fun _ _ => mem_univ _), (fun _ _ => mem_univ _), ?_, hc u v hγcost, hc w t hδcost⟩
  intro e he hf
  have hmem {u v : {v | v - a ∈ corTube k z h}} (p : (latticeGraph 1).Walk u.1 v.1)
      (hm : e ∈ (pre u v p).edges) : Sym2.map (latticeShift a) e ∈ p.edges := by
    have H := List.mem_map_of_mem (f := Sym2.map (latticeShift a).toHom) hm
    rwa [← Walk.edges_map (f := (latticeShift a).toHom) (p := pre u v p), hmap,
      Walk.edges_copy] at H
  exact hdis (hmem γ he) (hmem δ hf)

end FPPLattice
