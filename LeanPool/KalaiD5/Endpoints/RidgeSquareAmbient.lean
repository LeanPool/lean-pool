/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Geometry.ComplementaryRestriction
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.LocalGeometry.RidgeSquareSmall
public import LeanPool.KalaiD5.LocalGeometry.SquareIncidence
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# Three ambient steps of the ridge-square price

`X` is a full-dimensional polytope in a five-dimensional space, centred at `0`, with `f₀(X) = 16`
in (a) and (c). Facets are the faces of rank `5`.
* (a) `CentralAt.isFullFacet_or_isPyramid_of_ridge`: a facet `N` through a ridge `J` with six
  vertices and eleven edges is full, or has seven vertices, is the pyramid over `J` and has charge
  `f₁(J) - 8 = 3`.
* (b) `CentralAt.false_of_pentagonal_pyramid_ridge`: if `f₄(X) ≤ 20`, a facet `F` with eight
  vertices and at least ten facets has no facet `G` with six vertices and a pentagonal `2`-face. A
  repeated target pair gives complementary tetrahedra `S, S'` of `F`, which cut `G` in two
  triangles with disjoint vertex sets, while all triangles of the pentagonal pyramid `G` share its
  apex.
* (c) `CentralAt.isFullFacet_and_le_fv_two_of_tetrahedra`: if a facet `G ≠ F` contains a
  tetrahedral facet `R` of `F` and `-G` contains another one, `T`, then `F ∩ G = R`,
  `F ∩ -G = T`, `G` is full, and the edges of `X` in `F, -F, G, -G` number
  `2 f₁(F) + 2 f₁(G) - 24`, at most `f₁(X)`.

The edges of `X` in a set `H` are the faces of `X` of rank `2` contained in `H` (`edgesIn`),
counted by `Set.ncard`; for a face `H` they are the edges of `H` (`Face.natCard_rank_eq`). All
counts are of geometric faces.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Private helpers -/

/-- The vertices of a face `K ⊆ H` of `X` are vertices of the face `H`. -/
private theorem extremePoints_subset_of_subset {X K H : Set E} (hK : IsFaceOf K X)
    (hH : IsFaceOf H X) (hKH : K ⊆ H) : extremePoints ℝ K ⊆ extremePoints ℝ H := by
  rw [hK.extremePoints_eq, hH.extremePoints_eq]
  exact inter_subset_inter_left _ hKH

/-- A full-dimensional polytope in a five-dimensional space has dimension `5`. -/
private theorem finrank_vectorSpan_eq_five {X : Set E} (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) : finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- A facet of a full-dimensional five-polytope is a proper face. -/
private theorem coe_ne_of_rank_eq_five {X : Set E} (hfull : FullDim X) (h5 : finrank ℝ E = 5)
    {F : Face X} (hF : F.rank = 5) : (F : Set E) ≠ X :=
  F.coe_ne_of_rank_eq_finrank (hF.trans (finrank_vectorSpan_eq_five hfull h5).symm)
    (by rw [finrank_vectorSpan_eq_five hfull h5]; omega)

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace {X : Set E} (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The edges of `X` contained in `H`: the faces of `X` of rank `2` inside `H`. -/
private def edgesIn (X H : Set E) : Set (Face X) :=
  {K | (K : Set E) ⊆ H ∧ K.rank = 2}

/-- The edges of `X` inside a face `H` are the edges of `H`. -/
private theorem ncard_edgesIn {X : Set E} (H : Face X) :
    (edgesIn X (H : Set E)).ncard = Nat.card {K : Face (H : Set E) // K.rank = 2} := by
  rw [← Nat.card_coe_set_eq]
  exact (Face.natCard_rank_eq H 2).symm

/-- Edges of `X` inside disjoint sets are distinct, since edges are nonempty. -/
private theorem disjoint_edgesIn {X A B : Set E} (h : A ∩ B = ∅) :
    Disjoint (edgesIn X A) (edgesIn X B) := by
  rw [Set.disjoint_left]
  rintro K ⟨hKA, hK2⟩ ⟨hKB, -⟩
  obtain ⟨x, hx⟩ := K.nonempty_of_rank_eq_add_one (k := 1) hK2
  have hx' : x ∈ A ∩ B := ⟨hKA hx, hKB hx⟩
  rw [h] at hx'
  exact hx'

/-- A tetrahedron, a face of rank `4` with four vertices, has six edges. -/
private theorem natCard_edges_of_tetrahedron {X : Set E} (hX : PolytopeSet X) (K : Face X)
    (hK : K.rank = 4) (h4 : (extremePoints ℝ (K : Set E)).ncard = 4) :
    Nat.card {C : Face (K : Set E) // C.rank = 2} = 6 := by
  have h3 := K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  rw [hKp.natCard_rank_eq_choose (by rw [h3, h4]) 2, h3]
  rfl

/-- The edges of `X` in a tetrahedral face `K` and in its antipode `-K` number six each. -/
private theorem ncard_edgesIn_tetrahedron {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (K : Face X) (hK : K.rank = 4) (h4 : (extremePoints ℝ (K : Set E)).ncard = 4) :
    (edgesIn X (K : Set E)).ncard = 6 ∧ (edgesIn X (-(K : Set E))).ncard = 6 := by
  refine ⟨(ncard_edgesIn K).trans (natCard_edges_of_tetrahedron hX K hK h4), ?_⟩
  rw [show -(K : Set E) = (negFace hc K : Set E) from rfl, ncard_edgesIn]
  exact (natCard_rank_neg (K : Set E) 2).trans (natCard_edges_of_tetrahedron hX K hK h4)

/-- The edges of `X` in a facet `H` and in `-H` number `2 f₁(H)`. -/
private theorem ncard_edgesIn_union_neg {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (H : Face X) (hH : (H : Set E) ∩ -(H : Set E) = ∅) :
    (edgesIn X (H : Set E) ∪ edgesIn X (-(H : Set E))).ncard =
      2 * Nat.card {K : Face (H : Set E) // K.rank = 2} := by
  have := hX.finite_face
  rw [Set.ncard_union_eq (disjoint_edgesIn hH), ncard_edgesIn,
    show -(H : Set E) = (negFace hc H : Set E) from rfl, ncard_edgesIn,
    show Nat.card {K : Face (negFace hc H : Set E) // K.rank = 2} = _ from
      natCard_rank_neg (H : Set E) 2]
  ring

variable [FiniteDimensional ℝ E]

/-! ### (a): across a six-vertex ridge -/

omit [FiniteDimensional ℝ E] in
/-- **Ridge square ambient (a)**: let `X` be a full-dimensional five-polytope centred at `0`
with `16` vertices, `J` a ridge (rank `4`) with six vertices and eleven edges, and `N ⊇ J` a facet.
Then `N` is full, or `N` has seven vertices (`v(N) = 2`), is the pyramid over `J`, and has charge
`u(N) = f₁(J) - 8 = 3`. Indeed `V(J) ⊊ V(N)` gives `f₀(N) ≥ 7`, `2 f₀(N) ≤ 16`, and `f₀(N) = 8`
means `N` is full; at `f₀(N) = 7` the facet `J` of `N` misses one vertex of `N`. -/
theorem CentralAt.isFullFacet_or_isPyramid_of_ridge {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {N J : Face X} (hN : N.rank = 5) (hJ : J.rank = 4)
    (hJN : J ≤ N) (hJ6 : (extremePoints ℝ (J : Set E)).ncard = 6)
    (hJ11 : Nat.card {C : Face (J : Set E) // C.rank = 2} = 11) :
    IsFullFacet N ∨ (vertexSurplus (N : Set E) = 2 ∧ charge (N : Set E) = 3 ∧
      ∃ a : E, IsPyramid (N : Set E) (J : Set E) a) := by
  have hNp : PolytopeSet (N : Set E) := N.isFaceOf.polytopeSet hX
  have hJp : PolytopeSet (J : Set E) := J.isFaceOf.polytopeSet hX
  -- `V(J) ⊊ V(N)`, so `f₀(N) ≥ 7`
  have hsub : extremePoints ℝ (J : Set E) ⊆ extremePoints ℝ (N : Set E) :=
    extremePoints_subset_of_subset J.isFaceOf N.isFaceOf hJN
  have hne : extremePoints ℝ (J : Set E) ≠ extremePoints ℝ (N : Set E) := fun h ↦ by
    have hJN' : (J : Set E) = N := by
      rw [← hJp.convexHull_extremePoints, h, hNp.convexHull_extremePoints]
    have := Face.rank_eq_of_coe_eq hJN'
    omega
  have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne hne) hNp.extremePoints_finite
  -- `2 f₀(N) ≤ f₀(X) = 16`
  have hle : 2 * (extremePoints ℝ (N : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX N.isFaceOf
      (coe_ne_of_rank_eq_five hfull h5 hN)
  rcases (show (extremePoints ℝ (N : Set E)).ncard = 7 ∨
      (extremePoints ℝ (N : Set E)).ncard = 8 by omega) with h7 | h8
  · -- `J` is a facet of `N` missing exactly one vertex of `N`
    right
    let J' : Face (N : Set E) := ⟨J, J.isFaceOf.of_subset N.isFaceOf hJN⟩
    have hJ' : J'.rank = finrank ℝ (vectorSpan ℝ (N : Set E)) := by
      rw [N.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hN]
      exact (Face.rank_eq_of_coe_eq rfl).trans hJ
    obtain ⟨a, -, ha, R, hR⟩ := hNp.exists_isPyramid_of_ncard_add_one hJ'
      (show (extremePoints ℝ (J : Set E)).ncard + 1 = _ by rw [hJ6, h7])
    have hRJ : (J : Set E) = R := hR.eq_of_rank_eq_of_notMem J' hJ' ha
    rw [← hRJ] at hR
    have hu : charge (N : Set E) + 8 = Nat.card {C : Face (J : Set E) // C.rank = 2} :=
      hR.charge_add_eight_eq_of_seven h7
    rw [hJ11] at hu
    refine ⟨?_, ?_, a, hR⟩
    · simp [vertexSurplus, h7]
    · push_cast at hu
      linarith
  · left
    exact hc.isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull (by rw [hN, h5])
      (by omega)

/-! ### (b): no pentagonal pyramid at a repeated pair -/

omit [FiniteDimensional ℝ E] in
/-- **Ridge square ambient (b)**: let `X` be a full-dimensional five-polytope centred at `0`
with `f₄(X) ≤ 20`, and `F` a facet with eight vertices and at least ten facets. Then no facet `G`
of `F` with six vertices has a `2`-face `B` with five vertices. A repeated target pair gives
tetrahedral facets `S, S'` of `F` with disjoint vertex sets (complementary tetrahedra); they
meet `G` in triangles with disjoint vertex sets (complementary restriction), while every
`2`-face of `G` other than `B` is a triangle through the apex of `G` (square incidence (b2)). -/
theorem CentralAt.false_of_pentagonal_pyramid_ridge {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h20 : fv X 5 ≤ 20)
    {F : Face X} (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (h10 : 10 ≤ Nat.card {K : Face (F : Set E) // K.rank = 4}) {G : Face (F : Set E)}
    (hG : G.rank = 4) (hG6 : (extremePoints ℝ (G : Set E)).ncard = 6) {B : Face (G : Set E)}
    (hB : B.rank = 3) (hB5 : (extremePoints ℝ (B : Set E)).ncard = 5) : False := by
  obtain ⟨M, hM, hMp, -⟩ := hc.exists_complementary_tetrahedra hX hfull h5 hF h8
  -- `2 (r - |M|) + 2 ≤ 20` and `r ≥ 10`, so `M ≠ ∅`
  have hM0 : 0 < M.card := by
    have h10' : (10 : ℤ) ≤ Nat.card {K : Face (F : Set E) // K.rank = 4} := by exact_mod_cast h10
    have : (0 : ℤ) < M.card := by linarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hM0
  obtain ⟨hS, hS', -, hSn, hS'n, hdisj, -⟩ := hMp p hp
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hF4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  -- the triangles `S ∩ G` and `S' ∩ G` with disjoint vertex sets
  obtain ⟨-, -, T, T', -, -, hT, hT', hTn, hT'n, hTT'⟩ :=
    hFp.exists_complementary_restriction (d := 4) (by norm_num) hF4 (by rw [h8]) hG
      (by rw [hG6]) hS hSn hS' hS'n hdisj
  -- `G` is the pyramid over `B`; its other `2`-faces are triangles through the apex `x`
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hFp
  have hG3 := G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  obtain ⟨x, hxV, -, hall⟩ := hGp.exists_isPyramid_of_pentagon hG3 hG6 hB hB5
  have hmem : ∀ C : Face (G : Set E), C.rank + 1 = 4 →
      (extremePoints ℝ (C : Set E)).ncard + 1 = 4 → x ∈ extremePoints ℝ (C : Set E) := by
    intro C hC hCn
    have hCB : C ≠ B := by
      rintro rfl
      omega
    have hCV : extremePoints ℝ (C : Set E) = (C : Set E) ∩ extremePoints ℝ (G : Set E) :=
      C.isFaceOf.extremePoints_eq
    rw [hCV]
    exact ⟨(hall C (by omega) hCB).2, hxV⟩
  exact Set.disjoint_left.1 hTT' (hmem T hT hTn) (hmem T' hT' hT'n)

/-! ### (c): complementary tetrahedra -/

omit [FiniteDimensional ℝ E] in
/-- **Ridge square ambient (c)**: let `X` be a full-dimensional five-polytope centred at `0`
with `16` vertices, `F ≠ G` facets, and `R, T` facets of `F` with four vertices each, `R ⊆ G` and
`T ⊆ -G`. Then `G` is full, and `2 (f₁(F) + f₁(G)) ≤ f₁(X) + 24`. Here `F ∩ G = R` and
`F ∩ -G = T`, so `G` has the eight vertices `V(R) ∪ -V(T)`; the edges of `X`
in `F ∪ -F` and in `G ∪ -G` number `2 f₁(F)` and `2 f₁(G)`, and the common ones lie in
`R, T, -T, -R`, which have six edges each. -/
theorem CentralAt.isFullFacet_and_le_fv_two_of_tetrahedra {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F G : Face X} (hF : F.rank = 5) (hG : G.rank = 5)
    (hGF : G ≠ F) {R T : Face (F : Set E)} (hR : R.rank = 4) (hT : T.rank = 4)
    (hR4 : (extremePoints ℝ (R : Set E)).ncard = 4)
    (hT4 : (extremePoints ℝ (T : Set E)).ncard = 4)
    (hRG : (R : Set E) ⊆ G) (hTG : (T : Set E) ⊆ -(G : Set E)) :
    IsFullFacet G ∧ 2 * (fv (F : Set E) 2 + fv (G : Set E) 2) ≤ fv X 2 + 24 := by
  have hFF : (F : Set E) ∩ -(F : Set E) = ∅ :=
    hc.inter_neg_eq_empty F.isFaceOf (coe_ne_of_rank_eq_five hfull h5 hF)
  have hGG : (G : Set E) ∩ -(G : Set E) = ∅ :=
    hc.inter_neg_eq_empty G.isFaceOf (coe_ne_of_rank_eq_five hfull h5 hG)
  have hRF : F.ofFace R ≤ F := R.isFaceOf.isExtreme.subset
  have hTF : F.ofFace T ≤ F := T.isFaceOf.isExtreme.subset
  -- `F ∩ G = R` and `F ∩ -G = T`
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by rw [hF, Face.rank_ofFace, hR])
      (by rw [hG, Face.rank_ofFace, hR]) (Ne.symm hGF)
  have hnegG : (negFace hc G).rank = 5 := (Face.rank_eq_of_coe_eq_neg rfl).trans hG
  have hFnG : F ≠ negFace hc G := fun h ↦ by
    obtain ⟨x, hx⟩ := R.nonempty_of_rank_eq_add_one (k := 3) hR
    have hx' : x ∈ (G : Set E) ∩ -(G : Set E) :=
      ⟨hRG hx, show x ∈ (negFace hc G : Set E) from h ▸ R.isFaceOf.isExtreme.subset hx⟩
    rw [hGG] at hx'
    exact hx'
  have hFT : (F : Set E) ∩ -(G : Set E) = T :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hTF (show F.ofFace T ≤ negFace hc G from hTG)
      (by rw [hF, Face.rank_ofFace, hT]) (by rw [hnegG, Face.rank_ofFace, hT]) hFnG
  -- `G` contains the eight vertices `V(R) ∪ -V(T)`, so it is full
  have hTG' : -(T : Set E) ⊆ G := fun x hx ↦ by simpa using hTG hx
  have hVR : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (G : Set E) :=
    extremePoints_subset_of_subset (F.ofFace R).isFaceOf G.isFaceOf hRG
  have hVT : extremePoints ℝ (-(T : Set E)) ⊆ extremePoints ℝ (G : Set E) :=
    extremePoints_subset_of_subset (negFace hc (F.ofFace T)).isFaceOf G.isFaceOf hTG'
  have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (-(T : Set E))) := by
    rw [Set.disjoint_left]
    intro x hxR hxT
    have hxT' : x ∈ -(T : Set E) := extremePoints_subset hxT
    have hx' : x ∈ (F : Set E) ∩ -(F : Set E) :=
      ⟨hRF (extremePoints_subset hxR), show -x ∈ (F : Set E) from hTF hxT'⟩
    rw [hFF] at hx'
    exact hx'
  have hGfin : (extremePoints ℝ (G : Set E)).Finite :=
    (G.isFaceOf.polytopeSet hX).extremePoints_finite
  have h8 : 8 ≤ (extremePoints ℝ (G : Set E)).ncard := by
    have hu := Set.ncard_union_eq hdisj (hGfin.subset hVR) (hGfin.subset hVT)
    have h8' := Set.ncard_le_ncard (Set.union_subset hVR hVT) hGfin
    rw [hu, extremePoints_neg, Set.ncard_neg, hR4, hT4] at h8'
    exact h8'
  have hle : 2 * (extremePoints ℝ (G : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX G.isFaceOf
      (coe_ne_of_rank_eq_five hfull h5 hG)
  have hGfull : IsFullFacet G :=
    hc.isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull (by rw [hG, h5]) (by omega)
  refine ⟨hGfull, ?_⟩
  -- the edge count
  have := hX.finite_face
  set A := edgesIn X (F : Set E) ∪ edgesIn X (-(F : Set E)) with hA
  set B := edgesIn X (G : Set E) ∪ edgesIn X (-(G : Set E)) with hB
  have hAc : A.ncard = 2 * Nat.card {K : Face (F : Set E) // K.rank = 2} :=
    ncard_edgesIn_union_neg hX hc F hFF
  have hBc : B.ncard = 2 * Nat.card {K : Face (G : Set E) // K.rank = 2} :=
    ncard_edgesIn_union_neg hX hc G hGG
  have hABX : (A ∪ B).ncard ≤ Nat.card {K : Face X // K.rank = 2} := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_mono (Set.toFinite {K : Face X | K.rank = 2}) ?_
    rintro K ((⟨-, h⟩ | ⟨-, h⟩) | (⟨-, h⟩ | ⟨-, h⟩)) <;> exact h
  have hsub : A ∩ B ⊆ edgesIn X (R : Set E) ∪ edgesIn X (T : Set E) ∪
      edgesIn X (-(T : Set E)) ∪ edgesIn X (-(R : Set E)) := by
    rintro K ⟨(⟨hKF, h2⟩ | ⟨hKF, h2⟩), (⟨hKG, -⟩ | ⟨hKG, -⟩)⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hFG ▸ subset_inter hKF hKG, h2⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hFT ▸ subset_inter hKF hKG, h2⟩))
    · refine Or.inl (Or.inr ⟨fun x hx ↦ ?_, h2⟩)
      change -x ∈ (T : Set E)
      rw [← hFT]
      exact ⟨hKF hx, by simpa using hKG hx⟩
    · refine Or.inr ⟨fun x hx ↦ ?_, h2⟩
      change -x ∈ (R : Set E)
      rw [← hFG]
      exact ⟨hKF hx, hKG hx⟩
  have hR6 : (edgesIn X (R : Set E)).ncard = 6 ∧ (edgesIn X (-(R : Set E))).ncard = 6 :=
    ncard_edgesIn_tetrahedron hX hc (F.ofFace R) hR hR4
  have hT6 : (edgesIn X (T : Set E)).ncard = 6 ∧ (edgesIn X (-(T : Set E))).ncard = 6 :=
    ncard_edgesIn_tetrahedron hX hc (F.ofFace T) hT hT4
  have hAB : (A ∩ B).ncard ≤ 24 := by
    have e0 := Set.ncard_le_ncard hsub
    have e1 := Set.ncard_union_le (edgesIn X (R : Set E) ∪ edgesIn X (T : Set E) ∪
      edgesIn X (-(T : Set E))) (edgesIn X (-(R : Set E)))
    have e2 := Set.ncard_union_le (edgesIn X (R : Set E) ∪ edgesIn X (T : Set E))
      (edgesIn X (-(T : Set E)))
    have e3 := Set.ncard_union_le (edgesIn X (R : Set E)) (edgesIn X (T : Set E))
    omega
  have hIE := Set.ncard_union_add_ncard_inter A B
  simp only [fv]
  omega

end KalaiD5
