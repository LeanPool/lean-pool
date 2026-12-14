/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.ProductIntegral
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.WitnessBK
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The disjoint product inequality for walk functionals in the planar lattice. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance.Infra.FPP

private abbrev PosLemWalk := Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y

private theorem posLem_exists_threshold (S : Set ℝ) (hS : IsLowerSet S) (x : ℝ) :
    x ∈ S ↔ ∃ j : ℚ ⊕ Unit,
      Sum.elim (fun r : ℚ => (r : ℝ)) (fun _ => sSup S) j ∈ S ∧
      x ≤ Sum.elim (fun r : ℚ => (r : ℝ)) (fun _ => sSup S) j := by
  constructor
  · intro hx
    by_cases h : ∃ y ∈ S, x < y
    · obtain ⟨y, hy, hxy⟩ := h
      obtain ⟨r, hr, hry⟩ := exists_rat_btwn hxy
      exact ⟨Sum.inl r, hS hry.le hy, hr.le⟩
    · have hgreat : IsGreatest S x := ⟨hx, fun y hy => le_of_not_gt fun hxy => h ⟨y, hy, hxy⟩⟩
      exact ⟨Sum.inr (), hgreat.csSup_mem, hgreat.csSup_eq.ge⟩
  · rintro ⟨j, hj, hjx⟩
    exact hS hjx hj

private noncomputable def posLemWalkEdges (p : PosLemWalk) : Finset (Edge 1) :=
  Finset.univ.image (dartEdge p.2.2)

private theorem posLem_mem_walkEdges (p : PosLemWalk) (e : Edge 1) :
    e ∈ posLemWalkEdges p ↔ e.val ∈ p.2.2.edges := by
  classical
  rw [posLemWalkEdges, SimpleGraph.Walk.edges_eq_map_darts, List.mem_map]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨p.2.2.darts.get i, List.get_mem _ _, rfl⟩
  · rintro ⟨d, hd, he⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
    refine ⟨i, Subtype.ext ?_⟩
    change (p.2.2.darts.get i).edge = e.val
    rw [hi, he]

private theorem posLem_disjoint_walkEdges (p p' : PosLemWalk) :
    Disjoint (posLemWalkEdges p) (posLemWalkEdges p') ↔ List.Disjoint p.2.2.edges p'.2.2.edges := by
  rw [Finset.disjoint_left]
  constructor
  · intro h e he hp
    have hg : e ∈ (latticeGraph 1).edgeSet := p.2.2.edges_subset_edgeSet he
    exact h ((posLem_mem_walkEdges p ⟨e, hg⟩).2 he)
      ((posLem_mem_walkEdges p' ⟨e, hg⟩).2 hp)
  · intro h e he hp
    exact h ((posLem_mem_walkEdges p e).1 he) ((posLem_mem_walkEdges p' e).1 hp)

private theorem posLem_measure_walk_level_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {q : ℕ} (A : Fin q → Set PosLemWalk)
    (φ : Fin q → PosLemWalk → ℝ → ℝ≥0∞) (hφ : ∀ i p, Antitone (φ i p))
    (u : Fin q → ℝ) :
    P {ω | ∃ p : Fin q → PosLemWalk, (∀ i, p i ∈ A i) ∧
        Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) ∧
        ∀ i, u i ∈ posLemSlice (φ i (p i) (walkCost ω (p i).2.2 : ℝ))} ≤
      ∏ i, P {ω | ∃ p ∈ A i, u i ∈ posLemSlice (φ i p (walkCost ω p.2.2 : ℝ))} := by
  classical
  let T (i : Fin q) (p : PosLemWalk) : Set ℝ := {r | u i ∈ posLemSlice (φ i p r)}
  have hT i p : IsLowerSet (T i p) := fun _ _ hab hb =>
    ⟨hb.1, hb.2.trans_le (hφ i p hab)⟩
  let β (i : Fin q) (p : PosLemWalk × (ℚ ⊕ Unit)) :=
    Sum.elim (fun r : ℚ => (r : ℝ)) (fun _ => sSup (T i p.1)) p.2
  let A' (i : Fin q) : Set (PosLemWalk × (ℚ ⊕ Unit)) := {p | p.1 ∈ A i ∧ β i p ∈ T i p.1}
  let S (p : PosLemWalk × (ℚ ⊕ Unit)) := posLemWalkEdges p.1
  let c (p : PosLemWalk × (ℚ ⊕ Unit)) (ω : Config 1) : ℝ := walkCost ω p.1.2.2
  have hc p : Continuous (c p) := by
    change Continuous fun ω : Config 1 => (walkCost ω p.1.2.2 : ℝ)
    simp_rw [coe_walkCost_eq_sum]
    exact continuous_finsetSum _ fun _ _ => NNReal.continuous_coe.comp (continuous_apply _)
  have hm p : Monotone (c p) := by
    intro ω ω' h
    change (walkCost ω p.1.2.2 : ℝ) ≤ (walkCost ω' p.1.2.2 : ℝ)
    simp_rw [coe_walkCost_eq_sum]
    exact Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.2 (h (dartEdge p.1.2.2 j))
  have hs p ω ω' (h : ∀ e ∈ S p, ω e = ω' e) : c p ω = c p ω' := by
    change (walkCost ω p.1.2.2 : ℝ) = (walkCost ω' p.1.2.2 : ℝ)
    simp_rw [coe_walkCost_eq_sum]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg NNReal.toReal (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have he i p ω : c p ω ∈ T i p.1 ↔ ∃ j : ℚ ⊕ Unit, β i (p.1, j) ∈ T i p.1 ∧ c p ω ≤ β i (p.1, j) :=
    posLem_exists_threshold (T i p.1) (hT i p.1) (c p ω)
  rw [IsIIDWeights.eq_infinitePi hP]
  refine (measure_mono ?_).trans ((posLem_bk_countable_closed F A' S c hc hm hs β).trans ?_)
  · rintro ω ⟨p, hp, hd, hcost⟩
    have hex i := (he i (p i, Sum.inr ()) ω).1 (hcost i)
    choose j hj using hex
    exact ⟨fun i => (p i, j i), fun i => ⟨hp i, (hj i).1⟩,
      fun i i' hii' => (posLem_disjoint_walkEdges _ _).2 (hd hii'), fun i => (hj i).2⟩
  · apply Finset.prod_le_prod
    intro i _
    apply measure_mono
    rintro ω ⟨p, hp, hcost⟩
    exact ⟨p.1, hp.1, (hT i p.1) hcost hp.2⟩

/-- k:prod (pl:2636–2641): disjoint occurrence for suprema of costs-decreasing functionals. -/
theorem lintegral_iSup_disjoint_prod_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
  F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (q : ℕ)
    (A : Fin q → Set (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y))
    (φ : Fin q → (Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y) → ℝ → ℝ≥0∞)
    (hφ : ∀ i π, Antitone (φ i π)) :
    Measurable (fun ω => ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ)) ∧
    ∫⁻ ω, ⨆ (π : Fin q → Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : (∀ i, π i ∈ A i) ∧
          Pairwise (fun i j => List.Disjoint (π i).2.2.edges (π j).2.2.edges)),
        ∏ i, φ i (π i) (walkCost ω (π i).2.2 : ℝ) ∂P ≤
      ∏ i, ∫⁻ ω, ⨆ (π : Σ x : Vertex 1, Σ y : Vertex 1, (latticeGraph 1).Walk x y)
        (_ : π ∈ A i), φ i π (walkCost ω π.2.2 : ℝ) ∂P := by
  let R : Set (Fin q → PosLemWalk) := {p | (∀ i, p i ∈ A i) ∧
    Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges)}
  let f (i : Fin q) (p : PosLemWalk) (ω : Config 1) := φ i p (walkCost ω p.2.2 : ℝ)
  let g (i : Fin q) (ω : Config 1) := ⨆ p, ⨆ (_ : p ∈ A i), f i p ω
  have hf i p : Measurable (f i p) :=
    (hφ i p).measurable.comp (measurable_walkCost_real p.2.2)
  have hg i : Measurable (g i) := Measurable.iSup fun p => Measurable.iSup fun _ => hf i p
  refine ⟨Measurable.iSup fun p : Fin q → PosLemWalk => Measurable.iSup fun _ =>
    Finset.measurable_prod _ fun i _ => hf i (p i), ?_⟩
  change (∫⁻ ω, ⨆ p, ⨆ (_ : p ∈ R), ∏ i, f i (p i) ω ∂P) ≤ ∏ i, ∫⁻ ω, g i ω ∂P
  apply posLem_lintegral_iSup_prod P R f hf g hg
  intro u
  have hsub : {ω | ∃ p ∈ R, ∀ i, u i ∈ posLemSlice (f i (p i) ω)} ⊆
      {ω | ∃ p : Fin q → PosLemWalk, (∀ i, p i ∈ A i) ∧
        Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) ∧
        ∀ i, u i ∈ posLemSlice (f i (p i) ω)} :=
    fun _ ⟨p, hp, hu⟩ => ⟨p, hp.1, hp.2, hu⟩
  refine (measure_mono hsub).trans ((posLem_measure_walk_level_le F P hP A φ hφ u).trans ?_)
  apply Finset.prod_le_prod
  intro i _
  apply measure_mono
  rintro ω ⟨p, hp, hu⟩
  exact ⟨hu.1, hu.2.trans_le (le_iSup_of_le p (le_iSup (fun _ : p ∈ A i => f i p ω) hp))⟩

end FPPCurvature
