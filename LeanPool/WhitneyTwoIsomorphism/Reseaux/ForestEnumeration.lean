/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EffectiveDeterminants

/-! # Rooted spanning forest enumeration

The structural predicate from RootedForests is used to filter all edge subsets.
The cardinality characterization identifies this family with RootedSelections.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The family of all spanning forests with exactly one root per component. -/
noncomputable def Network.rootedSpanningForests (G : Network V E) (B : Finset V) :
    Finset (Finset E) := by
  classical
  exact Finset.univ.powerset.filter (fun S => (G.restrictEdges S).IsRootedForest B)

omit [Fintype V] [DecidableEq V] in
/-- Membership is characterized by the structural forest predicate. -/
theorem Network.mem_rootedSpanningForests (G : Network V E) (B : Finset V)
    (S : Finset E) :
    S ∈ G.rootedSpanningForests B ↔ (G.restrictEdges S).IsRootedForest B := by
  classical
  simp [Network.rootedSpanningForests]

/-- Forgetting the cardinality certificate identifies the two finite families. -/
theorem Network.card_rootedEdgeSelections_eq_card_rootedSpanningForests
    (G : Network V E) (B : Finset V) :
    (G.rootedEdgeSelections B).card = (G.rootedSpanningForests B).card := by
  classical
  have hsum : (∑ s ∈ G.rootedEdgeSelections B, (1 : ℕ)) =
      ∑ S ∈ G.rootedSpanningForests B, (1 : ℕ) := by
    apply Finset.sum_bij (fun s _ => s.val)
    · intro s hs
      apply (G.mem_rootedSpanningForests B s.val).mpr
      apply ((G.restrictEdges s.val).isRootedForest_iff_reachesBoundary_card B).mpr
      refine ⟨?_, ?_⟩
      · simpa [Network.rootedEdgeSelections] using hs
      · rw [Fintype.card_coe]
        exact s.property
    · intro s _ t _ hst
      exact Subtype.ext hst
    · intro S hS
      have h := ((G.restrictEdges S).isRootedForest_iff_reachesBoundary_card B).mp
        ((G.mem_rootedSpanningForests B S).mp hS)
      have hc := h.2
      rw [Fintype.card_coe] at hc
      refine ⟨⟨S, hc⟩, ?_, rfl⟩
      simpa [Network.rootedEdgeSelections] using h.1
    · intros
      rfl
  simpa using hsum

/-- The principal-minor matrix-tree theorem for indexed edges and arbitrary roots. -/
theorem Network.reducedLaplacian_det_eq_card_rootedSpanningForests
    (G : Network V E) (B : Finset V) :
    (G.reducedLaplacian B ℤ).det = (G.rootedSpanningForests B).card := by
  rw [G.reducedLaplacian_det_eq_card_rootedEdgeSelections,
    G.card_rootedEdgeSelections_eq_card_rootedSpanningForests]

/-- Spanning trees, represented by the singleton-root forest family. -/
noncomputable def Network.spanningTrees (G : Network V E) (b : V) : Finset (Finset E) :=
  G.rootedSpanningForests {b}

omit [Fintype V] [DecidableEq V] in
/-- A spanning tree connects all vertices to the chosen root and has only bridges. -/
theorem Network.mem_spanningTrees (G : Network V E) (b : V) (S : Finset E) :
    S ∈ G.spanningTrees b ↔
      (∀ v : V, (G.restrictEdges S).Reaches v b) ∧
      (∀ e : ↥S, ¬ ((G.restrictEdges S).restrictEdges (Finset.univ.erase e)).Reaches
        ((G.restrictEdges S).tail e) ((G.restrictEdges S).head e)) := by
  rw [Network.spanningTrees, G.mem_rootedSpanningForests]
  simp [Network.IsRootedForest, Network.ReachesBoundary]

omit [Fintype V] [DecidableEq V] in
/-- The spanning tree family does not depend on the chosen root. -/
theorem Network.spanningTrees_eq (G : Network V E) (a b : V) :
    G.spanningTrees a = G.spanningTrees b := by
  ext S
  rw [G.mem_spanningTrees a S, G.mem_spanningTrees b S]
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨fun v => (h v).trans ((G.restrictEdges S).reaches_reverse_path (h b)), hb⟩
  · rintro ⟨h, hb⟩
    exact ⟨fun v => (h v).trans ((G.restrictEdges S).reaches_reverse_path (h a)), hb⟩

/-- Kirchhoff's matrix-tree theorem for the singleton principal minor. -/
theorem Network.reducedLaplacian_singleton_det_eq_card_spanningTrees
    (G : Network V E) (b : V) :
    (G.reducedLaplacian {b} ℤ).det = (G.spanningTrees b).card :=
  G.reducedLaplacian_det_eq_card_rootedSpanningForests {b}

/-- Effective conductance as a ratio of counts (real division). -/
theorem Network.effectiveConductance_eq_tree_forest_ratio (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hr =
      ((G.spanningTrees b).card : ℝ) / ((G.rootedSpanningForests {a, b}).card : ℝ) := by
  simp only [G.effectiveConductance_eq_int_det_div a b hne hr,
    G.reducedLaplacian_singleton_det_eq_card_spanningTrees,
    G.reducedLaplacian_det_eq_card_rootedSpanningForests, Int.cast_natCast]

/-- Effective resistance as a ratio of counts (real division). -/
theorem Network.effectiveResistance_eq_forest_tree_ratio (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    G.effectiveResistance a b hne hr hab =
      ((G.rootedSpanningForests {a, b}).card : ℝ) / ((G.spanningTrees b).card : ℝ) := by
  simp only [G.effectiveResistance_eq_int_det_div a b hne hr hab,
    G.reducedLaplacian_singleton_det_eq_card_spanningTrees b,
    G.reducedLaplacian_det_eq_card_rootedSpanningForests {a, b}, Int.cast_natCast]

end Theorie.Reseaux
