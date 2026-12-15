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
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.BK.Countable
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Law
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BK.Paths

/-! The weighted van den Berg–Kesten inequality for planar lattice configurations.
The law can have atoms, and the witness families can be uncountable. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal BigOperators

theorem measurableSet_witnessEvent (W : Set (Finset (Edge 1) × ℝ)) :
    MeasurableSet (witnessEvent W) := by
  obtain ⟨V, hV, heq, _⟩ := exists_countable_witness_reduction (fun _ : Fin 1 => W)
  rw [← heq 0]
  have hUnion : witnessEvent (V 0) =
      ⋃ p : V 0, {ω : Config 1 | ∑ e ∈ p.val.1, (ω e : ℝ) < p.val.2} := by
    ext ω
    simp only [witnessEvent, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨p, hp, ht⟩ => ⟨⟨p, hp⟩, ht⟩, fun ⟨p, ht⟩ => ⟨p, p.property, ht⟩⟩
  let _ : Countable (V 0) := (hV 0).to_subtype
  rw [hUnion]
  exact MeasurableSet.iUnion fun p => measurableSet_lt
    (Finset.measurable_sum _ fun e _ => measurable_coe_nnreal_real.comp (measurable_pi_apply e))
    measurable_const

open AhlbergHoffman.Bridge

private def bkWitnessEquiv :
    Finset AhlbergHoffman.Edge × ℝ ≃ Finset (Edge 1) × ℝ :=
  edgeEquiv.finsetCongr.prodCongr (Equiv.refl ℝ)

private theorem bkWitness_sum (ω : AhlbergHoffman.Config)
    (p : Finset AhlbergHoffman.Edge × ℝ) :
    ∑ e ∈ (bkWitnessEquiv p).1, (configEquiv ω e : ℝ) = ∑ e ∈ p.1, (ω e : ℝ) := by
  change ∑ e ∈ p.1.map edgeEquiv.toEmbedding, (configEquiv ω e : ℝ) = _
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ => congrArg NNReal.toReal (configEquiv_edgeEquiv ω e)

private theorem bkWitness_disjoint (p q : Finset AhlbergHoffman.Edge × ℝ) :
    Disjoint (bkWitnessEquiv p).1 (bkWitnessEquiv q).1 ↔ Disjoint p.1 q.1 :=
  Finset.disjoint_map _

private theorem bk_preimage_witnessEvent (V : Set (Finset (Edge 1) × ℝ)) :
    configEquiv ⁻¹' witnessEvent V = AhlbergHoffman.R413.pathEvent (bkWitnessEquiv ⁻¹' V) := by
  ext ω
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨p, rfl⟩ := bkWitnessEquiv.surjective p
    rw [bkWitness_sum] at ht
    exact ⟨p, hp, ht⟩
  · rintro ⟨p, hp, ht⟩
    exact ⟨bkWitnessEquiv p, hp, (bkWitness_sum ω p).trans_lt ht⟩

private theorem bk_preimage_disjointWitnessEvent {q : ℕ}
    (V : Fin q → Set (Finset (Edge 1) × ℝ)) :
    configEquiv ⁻¹' disjointWitnessEvent V =
      AhlbergHoffman.R413.disjPathEvent (fun k => bkWitnessEquiv ⁻¹' V k) := by
  ext ω
  constructor
  · rintro ⟨w, hw, hd, ht⟩
    let u k := bkWitnessEquiv.symm (w k)
    have hu k : bkWitnessEquiv (u k) = w k := bkWitnessEquiv.apply_symm_apply _
    refine ⟨u, fun k => ?_, fun k l hkl => (bkWitness_disjoint _ _).mp ?_, fun k => ?_⟩
    · change bkWitnessEquiv (u k) ∈ V k
      rw [hu]
      exact hw k
    · simpa only [hu] using hd hkl
    · rw [← bkWitness_sum ω (u k), hu]
      exact ht k
  · rintro ⟨w, hw, hd, ht⟩
    exact ⟨fun k => bkWitnessEquiv (w k), hw,
      fun k l hkl => (bkWitness_disjoint _ _).mpr (hd hkl),
      fun k => (bkWitness_sum ω (w k)).trans_lt (ht k)⟩

private theorem bk_map_configEquiv (P : Measure (Config 1)) :
    (P.map configEquiv.symm).map configEquiv = P := by
  rw [Measure.map_map configEquiv.measurable configEquiv.symm.measurable]
  simp only [Function.comp_def, MeasurableEquiv.apply_symm_apply, Measure.map_id']

private theorem bk_measure_preimage (P : Measure (Config 1)) (A : Set (Config 1)) :
    P A = P.map configEquiv.symm (configEquiv ⁻¹' A) := by
  calc P A = (P.map configEquiv.symm).map configEquiv A :=
        congrArg (fun M : Measure (Config 1) => M A) (bk_map_configEquiv P).symm
    _ = _ := MeasurableEquiv.map_apply _ _

/-- **van den Berg–Kesten** for disjoint occurrence of strict cheap-witness events, i.i.d. weights
with
an arbitrary law (atoms allowed). -/
theorem measure_disjointWitnessEvent_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {q : ℕ}
    (W : Fin q → Set (Finset (Edge 1) × ℝ)) :
    P (disjointWitnessEvent W) ≤ ∏ k, P (witnessEvent (W k)) := by
  obtain ⟨V, hc, hV, hd⟩ := exists_countable_witness_reduction W
  let Q := P.map configEquiv.symm
  have hQ : AhlbergHoffman.IsIIDWeights Q F :=
    (isIIDWeights_map_iff Q F).mpr (bk_map_configEquiv P ▸ hP)
  have hc' k : (bkWitnessEquiv ⁻¹' V k).Countable :=
    (hc k).preimage bkWitnessEquiv.injective
  simp_rw [← hd, ← hV, bk_measure_preimage P,
    bk_preimage_disjointWitnessEvent, bk_preimage_witnessEvent]
  exact AhlbergHoffman.Strict.BK.measure_disjPathEvent_le_countable hQ _ hc'

private theorem bk_mem_edges_walkEquiv {u v : ℤ × ℤ} (p : AhlbergHoffman.grid.Walk u v)
    {e : AhlbergHoffman.Edge} (he : e ∈ AhlbergHoffman.Strict.BK.walkEdges p) :
    (edgeEquiv e).val ∈ (walkEquiv u v p).edges := by
  classical
  have hm := List.mem_toFinset.mp he
  rw [AhlbergHoffman.R418.edgeList, List.mem_map] at hm
  obtain ⟨d, hd, rfl⟩ := hm
  change (edgeEquiv ⟨d.edge, d.edge_mem⟩).val ∈ (p.map gridIso.toHom).edges
  rw [SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_eq_map_darts, List.map_map]
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

/-- BK for edge-disjoint cheap walks (corridors.tex, lattice.tex: disjoint geodesic segments). -/
theorem measure_exists_disjoint_walks_lt_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) {q : ℕ} (x y : Fin q → Vertex 1)
    (s : Fin q → ℝ) :
    P {ω | ∃ p : ∀ k, (latticeGraph 1).Walk (x k) (y k),
        Pairwise (fun k l => List.Disjoint (p k).edges (p l).edges) ∧
        ∀ k, (walkCost ω (p k) : ℝ) < s k} ≤
      ∏ k, P {ω | (passageTime ω (x k) (y k) : ℝ) < s k} := by
  classical
  have hsurj : Function.Surjective (fun z : Fin q → ℤ × ℤ => fun k => toVertex (z k)) :=
    fun z => ⟨fun k => toVertex.symm (z k), funext fun _ => toVertex.apply_symm_apply _⟩
  obtain ⟨x, rfl⟩ := hsurj x
  obtain ⟨y, rfl⟩ := hsurj y
  let Q := P.map configEquiv.symm
  have hQ : AhlbergHoffman.IsIIDWeights Q F :=
    (isIIDWeights_map_iff Q F).mpr (bk_map_configEquiv P ▸ hP)
  have hsub :
      configEquiv ⁻¹' {ω | ∃ p : ∀ k, (latticeGraph 1).Walk (toVertex (x k)) (toVertex (y k)),
        Pairwise (fun k l => List.Disjoint (p k).edges (p l).edges) ∧
        ∀ k, (walkCost ω (p k) : ℝ) < s k} ⊆
      {ω | ∃ p : ∀ k, AhlbergHoffman.grid.Walk (x k) (y k),
        Pairwise (fun k l => Disjoint (AhlbergHoffman.Strict.BK.walkEdges (p k))
          (AhlbergHoffman.Strict.BK.walkEdges (p l))) ∧
        ∀ k, (AhlbergHoffman.walkCost ω (p k) : ℝ) < s k} := by
    rintro ω ⟨p, hd, ht⟩
    let r k := (walkEquiv (x k) (y k)).symm (p k)
    have hr k : walkEquiv (x k) (y k) (r k) = p k := Equiv.apply_symm_apply _ _
    refine ⟨r, fun k l hkl => Finset.disjoint_left.mpr ?_, fun k => ?_⟩
    · intro e hek hel
      have hk := bk_mem_edges_walkEquiv (r k) hek
      have hl := bk_mem_edges_walkEquiv (r l) hel
      rw [hr] at hk hl
      exact hd hkl hk hl
    · rw [← walkCost_walkEquiv ω (r k), hr]
      exact ht k
  simp_rw [bk_measure_preimage P]
  refine (measure_mono hsub).trans ?_
  simpa only [passageTime_eq, preimage_ofPred_eq] using
    AhlbergHoffman.Strict.BK.measure_exists_disjoint_walks_lt_le hQ x y s

end FPPLattice
