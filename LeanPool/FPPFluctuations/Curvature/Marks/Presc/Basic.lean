/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Layer-copy visits and closeness for prescribed channels. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A visit gives a box vertex on the walk. -/
theorem VisitsBox.exists_mem_support {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (h : VisitsBox L box p) : ∃ z ∈ p.support, z ∈ box := by
  obtain ⟨d, hd, _, _, _, _, z, hz, _, hzbox⟩ := h
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact ⟨_, p.dart_fst_mem_support_of_mem_darts hd, hzbox⟩
  · exact ⟨_, p.dart_snd_mem_support_of_mem_darts hd, hzbox⟩

/-- Visiting is monotone in the box. -/
theorem VisitsBox.mono {L : ℕ} {box box' : Set (Vertex 1)} (hb : box ⊆ box') {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (h : VisitsBox L box p) : VisitsBox L box' p := by
  obtain ⟨d, hd, e, he, hj, hl, z, hzd, hze, hzbox⟩ := h
  have he' : e ∈ edgesWithin L box' := ⟨he.1, fun w hw => hb (he.2 w hw)⟩
  exact ⟨d, hd, e, he', hj, hl, z, hzd, hze, hb hzbox⟩

/-- Visits of a concatenation are visits of one of the pieces. -/
theorem visitsBox_append_iff {L : ℕ} {box : Set (Vertex 1)} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) :
    VisitsBox L box (p.append q) ↔ VisitsBox L box p ∨ VisitsBox L box q := by
  constructor
  · rintro ⟨d, hd, hvisit⟩
    rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
    exact hd.elim (fun h => Or.inl ⟨d, h, hvisit⟩) (fun h => Or.inr ⟨d, h, hvisit⟩)
  · rintro (⟨d, hd, hvisit⟩ | ⟨d, hd, hvisit⟩)
    · exact ⟨d, by rw [SimpleGraph.Walk.darts_append, List.mem_append]; exact Or.inl hd, hvisit⟩
    · exact ⟨d, by rw [SimpleGraph.Walk.darts_append, List.mem_append]; exact Or.inr hd, hvisit⟩

private theorem visitsBox_of_reverse {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (h : VisitsBox L box p.reverse) : VisitsBox L box p := by
  obtain ⟨d, hd, e, he, hj, hl, z, hzd, hze, hzbox⟩ := h
  have hedge : (⟨d.symm.edge, d.symm.edge_mem⟩ : Edge 1) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext (SimpleGraph.Dart.edge_symm d)
  exact ⟨d.symm, SimpleGraph.Walk.mem_darts_reverse.mp hd, e, he, hedge.symm ▸ hj,
    hedge.symm ▸ hl, z, (SimpleGraph.Dart.edge_symm d).symm ▸ hzd, hze, hzbox⟩

/-- Visits of the reversed walk. -/
theorem visitsBox_reverse_iff {L : ℕ} {box : Set (Vertex 1)} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) : VisitsBox L box p.reverse ↔ VisitsBox L box p := by
  refine ⟨visitsBox_of_reverse, fun h => visitsBox_of_reverse (p := p.reverse) ?_⟩
  rwa [SimpleGraph.Walk.reverse_reverse]

/-- A visit of a box contained in a union of boxes is a visit of the union (the form used for
`⋃ a ∈ Ach, candidateBox …`). -/
theorem VisitsBox.biUnion {ι : Type*} {L : ℕ} (A : Set ι) (B : ι → Set (Vertex 1)) {a : ι}
    (ha : a ∈ A) {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} (h : VisitsBox L (B a) p) :
    VisitsBox L (⋃ a ∈ A, B a) p := by
  exact h.mono (Set.subset_biUnion_of_mem ha)

/-- The new (b) implies the CM-DEFS (b) restricted to visiting walks: the old conclusion at box
vertices follows from closeness at every vertex. -/
theorem ChannelPrescribes.close_of_visits (μ : PtNorm 1) (t r α S H ε : ℝ) (L : ℕ) (i₀ : ℤ)
    (ℓ : ℕ) (y₀ : ℤ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ) (box : Set (Vertex 1))
    (ω : Config 1) (h : ChannelPrescribes μ t r α S H ε L i₀ ℓ y₀ f b box ω) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i₀ (i₀ + ℓ) p) (hv : VisitsBox L box p)
    (hc : reducedCost μ t (deriv (slopeCost μ) t) ω p / scaleR μ r t ≤ -S + H) :
    ∃ l, ∀ z ∈ p.support, |channelHeight μ t r L i₀ y₀ z - f l (channelTime L r i₀ z)| ≤ ε := by
  obtain ⟨_, _, l, hclose, _⟩ := h.2 u v p hp hv hc
  exact ⟨l, hclose⟩

end FPPCurvature
