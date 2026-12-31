/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib (The Formal Papers Authors, Apache-2.0).
PaperLib.Topology.JordanCurve.PlanarGraph.Basic
Revision a83cc06f548cf3e81555fba2de928e8d66fbe8e5
Selected lines 72–85, 100–127, 138–153, 161–166, 173–191, 552–566, 624–627, 640–643.
Imports and surrounding sections have been adapted for this package.

Reference from the original module

* Guofei Zhou, *Some New Methods for Constructing 4-critical Planar Graphs*, arXiv:1508.07526
  (2015) (source licensed under CC BY 4.0).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Topology.Path

import LeanPool.CrossingInequalities.Preliminaries.Arc

/-! # Topological plane drawings and their pullbacks -/

public section

namespace SimpleGraph

open Function Set

section DefsAndArcs

variable {V : Type*}

/-- A **topological planar drawing** of an undirected simple graph `G` on `V` in `ℂ` consists of an
injective vertex placement `ν : V → ℂ` together with continuous paths `γ h : Path (ν u) (ν v)` for
every oriented adjacency `h : G.Adj u v` such that each `γ h` is injective on `unitInterval` and
reversal-symmetric in trace, no placed vertex lies in any open edge interior `γ h '' Set.Ioo 0 1`,
and distinct unoriented edges `s(u, v) ≠ s(u', v')` have disjoint open interiors. -/
def IsPlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

/-- Point-free characterization of `SimpleGraph.IsPlanarDrawing`. -/
@[simp, grind =]
theorem isPlanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    G.IsPlanarDrawing ν γ ↔
      Injective ν ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
        ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
            Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  Iff.rfl

/-- Vertex placement injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_vertex {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Injective ν := hD.1

/-- Edge-arc injectivity in a planar drawing. -/
theorem IsPlanarDrawing.injective_arc {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a planar drawing. -/
theorem IsPlanarDrawing.range_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) : range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- No placed vertex belongs to any open edge interior in a planar drawing. -/
theorem IsPlanarDrawing.vertex_notMem_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : unitInterval) 1 := hD.2.2.2.1 h w

/-- Distinct unoriented edges in a planar drawing have disjoint open interiors. -/
theorem IsPlanarDrawing.disjoint_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1) :=
  hD.2.2.2.2 h h' hne

/-- A simple graph `G` is **topologically planar** when it admits a topological planar drawing in
`ℂ`. -/
def IsTopologicallyPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsPlanarDrawing ν γ

/-- Existential characterization of `SimpleGraph.IsTopologicallyPlanar`. -/
@[grind =]
theorem isTopologicallyPlanar_iff {G : SimpleGraph V} :
    G.IsTopologicallyPlanar ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        G.IsPlanarDrawing ν γ := Iff.rfl

private lemma mem_range_edge_breakdown {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v : V} (h : G.Adj u v) {z : ℂ} (hz : z ∈ range (γ h)) :
    z ∈ γ h '' Ioo (0 : unitInterval) 1 ∨ z = ν u ∨ z = ν v := by
  by_cases hzu : z = ν u
  · exact Or.inr (Or.inl hzu)
  · by_cases hzv : z = ν v
    · exact Or.inr (Or.inr hzv)
    · exact Or.inl ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h)) ▸
        ⟨hz, fun hm ↦ hm.elim hzu hzv⟩)

/-- A placed vertex `ν w` distinct from both endpoints `u` and `v` of an edge `h : G.Adj u v`
cannot lie on the closed edge trace `Set.range (γ h)`. -/
theorem IsPlanarDrawing.vertex_notMem_range {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u v w : V} (h : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ν w ∉ range (γ h) := fun hz ↦
  (mem_range_edge_breakdown hD h hz).elim (hD.vertex_notMem_image_Ioo h w)
    fun heq ↦ heq.elim (fun e ↦ hwu (hD.injective_vertex e)) (fun e ↦ hwv (hD.injective_vertex e))

end DefsAndArcs

section Permanence

variable {W V : Type*}

/-- Pulling a planar drawing of `G` back along a subgraph copy `f : Copy H G` yields a planar
drawing of `H`. -/
theorem IsPlanarDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    H.IsPlanarDrawing (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := by
  refine ⟨hD.injective_vertex.comp f.injective,
    fun _ _ h ↦ hD.injective_arc (f.toHom.map_adj h),
    fun _ _ h ↦ hD.range_symm (f.toHom.map_adj h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (f.toHom.map_adj h) (f w), ?_⟩
  intro u v u' v' h h' hne
  refine hD.disjoint_image_Ioo (f.toHom.map_adj h) (f.toHom.map_adj h') fun heq ↦ hne ?_
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [f.injective h1, f.injective h2]
  · rw [f.injective h1, f.injective h2, Sym2.eq_swap]

/-- Topological planarity pulls back along subgraph copies `Copy H G`. -/
theorem Copy.isTopologicallyPlanar {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar :=
  let ⟨_, _, hD⟩ := hG; ⟨_, _, hD.comap_copy f⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTopologicallyPlanar`. -/
theorem Iso.isTopologicallyPlanar_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    H.IsTopologicallyPlanar ↔ G.IsTopologicallyPlanar :=
  ⟨e.symm.toCopy.isTopologicallyPlanar, e.toCopy.isTopologicallyPlanar⟩

end Permanence

end SimpleGraph

end
