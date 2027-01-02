/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.Hypergraphon

/-!
# Densities and embeddings of the vertices

Reading independent uniform coordinates along an embedding of the vertices gives independent uniform
coordinates. So `t(F, W)` depends neither on the names of the vertices of `F` nor on its isolated
vertices.

## Main results

* `Hypergraphon.homDensity_mapEdges`: `t(φ(F), W) = t(F, W)` for an embedding `φ`.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {V V' : Type*} {k : ℕ}

/-- The image of a uniform hypergraph under an embedding of the vertices. -/
def mapEdges (φ : V ↪ V') (F : TauCeti.UniformHypergraph k V) : TauCeti.UniformHypergraph k V' where
  edges := F.edges.map (Finset.mapEmbedding φ).toEmbedding
  edge_card e he := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 he
    exact (Finset.card_map φ).trans (F.edge_card f hf)

theorem mem_edges_mapEdges {φ : V ↪ V'} {F : TauCeti.UniformHypergraph k V} {e : Finset V'} :
    e ∈ (mapEdges φ F).edges ↔ ∃ f ∈ F.edges, f.map φ = e := by
  simp [mapEdges]

namespace Hypergraphon

/-- **The density only depends on the edges**: `t(φ(F), W) = t(F, W)` for an embedding `φ` of the
vertices, whatever isolated vertices it adds. -/
theorem homDensity_mapEdges [Fintype V] [Fintype V'] (φ : V ↪ V')
    (F : TauCeti.UniformHypergraph k V) (W : Hypergraphon k) :
    homDensity (mapEdges φ F) W = homDensity F W := by
  have hpt : ∀ x : LowerFace V' k → I, ∏ e, W.edgeFactor (mapEdges φ F) e x =
      ∏ e, W.edgeFactor F e (pullback φ x) := by
    intro x
    let g : F.edges → (mapEdges φ F).edges := fun e =>
      ⟨e.val.map φ, mem_edges_mapEdges.2 ⟨e.val, e.property, rfl⟩⟩
    have hg : Function.Bijective g := by
      refine ⟨fun a b h => Subtype.ext (Finset.map_injective φ (congrArg Subtype.val h)), ?_⟩
      rintro ⟨e, he⟩
      obtain ⟨f, hf, rfl⟩ := mem_edges_mapEdges.1 he
      exact ⟨⟨f, hf⟩, rfl⟩
    refine (Fintype.prod_bijective g hg _ _ fun e => ?_).symm
    unfold edgeFactor
    rw [← pullback_trans]
    refine congrArg _ (W.apply_pullback_eq_of_range_eq ?_ x)
    rw [range_edgeEmb, Function.Embedding.coe_trans, Set.range_comp, range_edgeEmb,
      Finset.coe_map]
  unfold homDensity
  simp_rw [hpt]
  have h := measurePreserving_pullback (k := k) φ
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (Finset.measurable_fun_prod _ fun e _ => W.measurable_edgeFactor F e).aestronglyMeasurable]

end Hypergraphon

end HypergraphLimits
