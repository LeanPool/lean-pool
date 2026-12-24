/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Face

/-!
# Faces of faces, and edges

`Face.ofFace F G` views a face `G` of the face `F` of `P` as a face of `P`, with the same underlying
set and hence the same rank. An *edge* is a face of rank `2`; `IsEdge P x y` names its endpoints.
There is one notion of edge: the segment form is the lemma `isEdge_iff_isFaceOf_segment`.

Everything here is general: no reference to the dimension-five ambient space, and no topology.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

/-- A face `G` of a face `F` of `P`, viewed as a face of `P`, with the same underlying set
(a face of a face is a face). -/
def ofFace {P : Set E} (F : Face P) (G : Face (F : Set E)) : Face P :=
  ⟨G, G.isFaceOf.convex, F.isFaceOf.isExtreme.trans G.isFaceOf.isExtreme⟩

/-- `Face.ofFace` keeps the underlying set. -/
@[simp]
theorem coe_ofFace {P : Set E} (F : Face P) (G : Face (F : Set E)) :
    ((F.ofFace G : Face P) : Set E) = G :=
  rfl

/-- `Face.ofFace` keeps the rank, since the rank depends only on the underlying set. -/
@[simp]
theorem rank_ofFace {P : Set E} (F : Face P) (G : Face (F : Set E)) :
    (F.ofFace G).rank = G.rank :=
  rfl

end Face

/-- `[x, y]` is an edge of `P`: some face of `P` of rank `2` has the segment `[x, y]` as its
underlying set. Edges are the rank-`2` faces of `P`; `IsEdge` only names the endpoints. -/
def IsEdge (P : Set E) (x y : E) : Prop :=
  ∃ G : Face P, G.rank = 2 ∧ (G : Set E) = segment ℝ x y

/-- A face whose underlying set is the segment `[x, y]` has rank `2` iff `x ≠ y`. -/
theorem Face.rank_eq_two_iff_of_coe_eq_segment {P : Set E} (G : Face P) {x y : E}
    (hG : (G : Set E) = segment ℝ x y) : G.rank = 2 ↔ x ≠ y := by
  have hne : (G : Set E).Nonempty := hG ▸ ⟨x, left_mem_segment ℝ x y⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one G hne, hG, vectorSpan_segment]
  by_cases h : x = y
  · subst h
    rw [vsub_self, Submodule.span_zero_singleton, finrank_bot]
    simp
  · rw [finrank_span_singleton (by simpa [sub_eq_zero] using Ne.symm h)]
    simpa using h

/-- `[x, y]` is an edge of `P` iff `x ≠ y` and the segment `[x, y]` is a face
of `P`. -/
theorem isEdge_iff_isFaceOf_segment {P : Set E} {x y : E} :
    IsEdge P x y ↔ x ≠ y ∧ IsFaceOf (segment ℝ x y) P := by
  constructor
  · rintro ⟨G, hrank, hG⟩
    exact ⟨(G.rank_eq_two_iff_of_coe_eq_segment hG).1 hrank, hG ▸ G.isFaceOf⟩
  · rintro ⟨hxy, hface⟩
    exact ⟨⟨segment ℝ x y, hface⟩, (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 hxy, rfl⟩

/-- Being an edge does not depend on the order of the endpoints. -/
theorem IsEdge.symm {P : Set E} {x y : E} (h : IsEdge P x y) : IsEdge P y x := by
  obtain ⟨G, hrank, hG⟩ := h
  exact ⟨G, hrank, hG.trans (segment_symm ℝ x y)⟩

end KalaiD5
