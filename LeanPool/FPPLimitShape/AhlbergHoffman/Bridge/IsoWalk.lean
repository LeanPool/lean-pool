/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Walks along a graph isomorphism

For a graph isomorphism `f : G ≃g H`, mapping walks along `f` is a bijection
`G.Walk u v ≃ H.Walk (f u) (f v)`. It preserves length, support, paths and, for edge weights
that correspond under `f.mapEdgeSet`, the cost of a walk and hence the infimum of the costs.

* `AhlbergHoffman.Bridge.walkEquivOfIso`
* `AhlbergHoffman.Bridge.dartWeightSum_map`
* `AhlbergHoffman.Bridge.iInf_dartWeightSum_map`
-/

@[expose] public section

namespace AhlbergHoffman.Bridge

open scoped NNReal

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem copy_copy_self {a b a' b' : V} (p : G.Walk a b) (h1 : a = a') (h2 : b = b')
    (h3 : a' = a) (h4 : b' = b) : (p.copy h1 h2).copy h3 h4 = p := by
  subst h1 h2
  rfl

/-- Mapping walks along a graph isomorphism is an equivalence of walk types. -/
def walkEquivOfIso (f : G ≃g H) (u v : V) : G.Walk u v ≃ H.Walk (f u) (f v) where
  toFun p := p.map f.toHom
  invFun q := (q.map f.symm.toHom).copy (f.symm_apply_apply u) (f.symm_apply_apply v)
  left_inv p := by
    have h : f.symm.toHom.comp f.toHom = SimpleGraph.Hom.id := by
      ext x; exact f.symm_apply_apply x
    dsimp only
    rw [SimpleGraph.Walk.map_map, SimpleGraph.Walk.map_eq_of_eq p SimpleGraph.Hom.id h]
    simp only [SimpleGraph.Walk.map_id]
    exact copy_copy_self _ _ _ _ _
  right_inv q := by
    have h : f.toHom.comp f.symm.toHom = SimpleGraph.Hom.id := by
      ext x; exact f.apply_symm_apply x
    dsimp only
    rw [SimpleGraph.Walk.map_copy, SimpleGraph.Walk.map_map,
      SimpleGraph.Walk.map_eq_of_eq q SimpleGraph.Hom.id h]
    simp only [SimpleGraph.Walk.map_id]
    exact copy_copy_self _ _ _ _ _

theorem walkEquivOfIso_apply (f : G ≃g H) {u v : V} (p : G.Walk u v) :
    walkEquivOfIso f u v p = p.map f.toHom := rfl

theorem length_walkEquivOfIso (f : G ≃g H) {u v : V} (p : G.Walk u v) :
    (walkEquivOfIso f u v p).length = p.length := SimpleGraph.Walk.length_map _ _

theorem support_walkEquivOfIso (f : G ≃g H) {u v : V} (p : G.Walk u v) :
    (walkEquivOfIso f u v p).support = p.support.map f := SimpleGraph.Walk.support_map _ _

theorem isPath_walkEquivOfIso (f : G ≃g H) {u v : V} (p : G.Walk u v) :
    (walkEquivOfIso f u v p).IsPath ↔ p.IsPath :=
  SimpleGraph.Walk.isPath_map_iff_of_injective f.injective

/-- The sum of the weights along the darts of a walk (the cost of a walk). -/
def dartWeightSum (ω : G.edgeSet → ℝ≥0) {u v : V} (p : G.Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- Costs are preserved by `walkEquivOfIso` when the weights correspond under `mapEdgeSet`. -/
theorem dartWeightSum_map (f : G ≃g H) {ωG : G.edgeSet → ℝ≥0} {ωH : H.edgeSet → ℝ≥0}
    (hω : ∀ e, ωH (f.mapEdgeSet e) = ωG e) {u v : V} (p : G.Walk u v) :
    dartWeightSum ωH (walkEquivOfIso f u v p) = dartWeightSum ωG p := by
  unfold dartWeightSum
  rw [walkEquivOfIso_apply, SimpleGraph.Walk.darts_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  exact hω ⟨d.edge, d.edge_mem⟩

/-- Passage times are preserved by a graph isomorphism when the weights correspond. -/
theorem iInf_dartWeightSum_map (f : G ≃g H) {ωG : G.edgeSet → ℝ≥0} {ωH : H.edgeSet → ℝ≥0}
    (hω : ∀ e, ωH (f.mapEdgeSet e) = ωG e) (u v : V) :
    ⨅ p : G.Walk u v, dartWeightSum ωG p = ⨅ q : H.Walk (f u) (f v), dartWeightSum ωH q := by
  rw [← (walkEquivOfIso f u v).iInf_comp]
  exact iInf_congr fun p => (dartWeightSum_map f hω p).symm

end AhlbergHoffman.Bridge
