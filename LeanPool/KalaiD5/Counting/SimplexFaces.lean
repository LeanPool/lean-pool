/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.SimplexFaces
public import LeanPool.KalaiD5.Geometry.CentralFaces

/-!
# Simplicial polytopes and polytopes with `dim + 1` vertices

* `IsSimplicial P`: every facet (a face of rank `dim P`) has rank-many vertices, that is,
  `dim F + 1`. This is a condition on the actual faces of `P`, not on face numbers.
* For a polytope `S` with `dim S + 1` vertices:
  - (a) `PolytopeSet.exists_affineSimplex_of_ncard_extremePoints_eq`: the vertices are the points of
    an affine `dim S`-simplex `s` with `s.closedInterior = S`;
  - (b) `PolytopeSet.natCard_rank_eq_choose`: `S` has `C(dim S + 1, k)` faces of rank `k`;
  - (c) `PolytopeSet.ncard_extremePoints_face_eq_rank`: every face `G` has `rk G` vertices.

The proof transports through (a) and `exists_orderIso_finset_closedInterior`: faces of rank `k`
correspond to `k`-element subsets of `Fin (dim S + 1)`, and `V(G) = V(S) ∩ G` is the image of the
index set of `G` under the injective `s.points`. No finite-dimensionality of `E` is assumed.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set `P` is *simplicial* if every facet `F` of `P`, a
face of rank `dim P`, has exactly `rk F = dim F + 1` vertices: every facet is a simplex. This is a
geometric condition on the actual faces of `P`, not a condition on face numbers. -/
def IsSimplicial (P : Set E) : Prop :=
  ∀ F : Face P, F.rank = finrank ℝ (vectorSpan ℝ P) →
    (extremePoints ℝ (F : Set E)).ncard = F.rank

namespace PolytopeSet

variable {S : Set E}

/-- A polytope with `dim S + 1` vertices is the closed interior of an affine `dim S`-simplex whose
points enumerate the vertices: `d + 1` points whose vector
span has dimension `d` are affinely independent, and `S = conv V(S)`. -/
theorem exists_affineSimplex_of_ncard_extremePoints_eq (hS : PolytopeSet S)
    (hn : (extremePoints ℝ S).ncard = finrank ℝ (vectorSpan ℝ S) + 1) :
    ∃ s : Affine.Simplex ℝ E (finrank ℝ (vectorSpan ℝ S)),
      Set.range s.points = extremePoints ℝ S ∧ s.closedInterior = S := by
  have hfin := hS.extremePoints_finite
  have := hfin.to_subtype
  let eqv : Fin (finrank ℝ (vectorSpan ℝ S) + 1) ≃ extremePoints ℝ S :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans hn)).symm
  let p : Fin (finrank ℝ (vectorSpan ℝ S) + 1) → E := fun i ↦ (eqv i : E)
  have hrange : Set.range p = extremePoints ℝ S := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp [p]⟩⟩
    rintro ⟨i, rfl⟩
    exact (eqv i).property
  have hind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ p (Fintype.card_fin _), hrange,
      hS.vectorSpan_extremePoints]
  refine ⟨⟨p, hind⟩, hrange, ?_⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  change convexHull ℝ (Set.range p) = S
  rw [hrange, hS.convexHull_extremePoints]

/-- Transport of the face poset of `S` along an equality `T = S`: the faces of `T` are the faces of
`S`, with the same carriers and ranks. -/
private def faceCongr {T : Set E} (h : T = S) : Face T ≃ Face S where
  toFun G := ⟨G, h ▸ G.isFaceOf⟩
  invFun G := ⟨G, h ▸ G.isFaceOf⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of a face depends only on its carrier. -/
private theorem rank_faceCongr_symm {T : Set E} (h : T = S) (G : Face S) :
    ((faceCongr h).symm G).rank = G.rank := rfl

/-- The faces of rank `k` of a polytope with `dim S + 1` vertices are counted by `C(dim S + 1, k)`:
they correspond to the `k`-element sets of vertices. -/
theorem natCard_rank_eq_choose (hS : PolytopeSet S)
    (hn : (extremePoints ℝ S).ncard = finrank ℝ (vectorSpan ℝ S) + 1) (k : ℕ) :
    Nat.card {G : Face S // G.rank = k} = (finrank ℝ (vectorSpan ℝ S) + 1).choose k := by
  obtain ⟨s, -, hs⟩ := hS.exists_affineSimplex_of_ncard_extremePoints_eq hn
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  let f : Face S ≃ Finset (Fin (finrank ℝ (vectorSpan ℝ S) + 1)) :=
    (faceCongr hs).symm.trans e.toEquiv
  have hf : ∀ G : Face S, G.rank = (f G).card := fun G ↦
    (rank_faceCongr_symm hs G).symm.trans (he _).1
  rw [Nat.card_congr (f.subtypeEquiv (q := fun t ↦ t.card = k) fun G ↦ by rw [hf G]),
    Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin]

/-- Every face of a polytope with `dim S + 1` vertices has rank-many vertices: `V(G) = V(S) ∩ G` is
the image of the index set of `G` under the injective enumeration of the vertices. -/
theorem ncard_extremePoints_face_eq_rank (hS : PolytopeSet S)
    (hn : (extremePoints ℝ S).ncard = finrank ℝ (vectorSpan ℝ S) + 1) (G : Face S) :
    (extremePoints ℝ (G : Set E)).ncard = G.rank := by
  obtain ⟨s, hrange, hs⟩ := hS.exists_affineSimplex_of_ncard_extremePoints_eq hn
  obtain ⟨e, he, -⟩ := exists_orderIso_finset_closedInterior s
  set G' := (faceCongr hs).symm G
  have himage : extremePoints ℝ (G : Set E) =
      s.points '' ((e G' : Finset (Fin (finrank ℝ (vectorSpan ℝ S) + 1))) : Set _) := by
    have hV : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ S :=
      G.isFaceOf.extremePoints_eq
    rw [hV, ← hrange]
    ext x
    simp only [mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, (he G').2]
    constructor
    · rintro ⟨hx, j, rfl⟩
      exact ⟨j, hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j, rfl⟩
  rw [himage, ncard_image_of_injective _ s.independent.injective, ncard_coe_finset,
    ← (he G').1, rank_faceCongr_symm]

/-- Any two distinct vertices of a polytope with `dim S + 1` vertices span an edge: `S` is an affine
simplex `s` by (a), and the face of `s` on the two indices is the segment of the two vertices. -/
theorem isEdge_of_ncard_extremePoints_eq (hS : PolytopeSet S)
    (hn : (extremePoints ℝ S).ncard = finrank ℝ (vectorSpan ℝ S) + 1) {x y : E}
    (hx : x ∈ extremePoints ℝ S) (hy : y ∈ extremePoints ℝ S) (hxy : x ≠ y) : IsEdge S x y := by
  classical
  obtain ⟨s, hrange, hs⟩ := hS.exists_affineSimplex_of_ncard_extremePoints_eq hn
  rw [← hrange] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun h ↦ hxy (by rw [h])
  have hcard : ({i, j} : Finset _).card = 1 + 1 := by simp [Finset.card_pair hij]
  refine isEdge_iff_isFaceOf_segment.2 ⟨hxy, ?_⟩
  have h := isFaceOf_closedInterior_face s hcard
  rw [hs] at h
  convert h using 1
  rw [← Affine.Simplex.convexHull_eq_closedInterior, Affine.Simplex.range_face_points]
  simp [convexHull_pair]

end PolytopeSet

end KalaiD5
