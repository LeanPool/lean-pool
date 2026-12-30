/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceNeighbours
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.LocalGeometry.TypeATetrahedra

/-!
# Tetrahedral neighbours of a source

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard` and
`mk = Quotient.mk (antipodalSetoid X 5)`. `X` is a full-dimensional five-polytope centred at `0`;
`F` is a source (a facet of type `A`), `T` a ridge of `F` with four vertices, and `H ≠ F` the facet
through `T`, the neighbour of `F` across `T`.

* (a) `CentralAt.mk_ne_and_not_isPrismAdjacent_of_tetraRidge`: the node `{H, -H}` is different
  from `{F, -F}` and is not a prism neighbour of it. `f₀ X = 18` is not used.
* (b) `CentralAt.not_isPrismAdjacent_of_tetraRidge`: if `f₀ X = 18` and `H` is a source too, no node
  is a prism neighbour of both `{F, -F}` and `{H, -H}`.

Both use `CentralAt.isPrismAdjacent_mk_iff` and `CombEquiv.typeA_tetrahedra` (b) in the polytopes
`F` and `H`. The count `t ≥ 6` is not stated here; capacity count derives it.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- Two members of the same antipodal pair of facets are equal or antipodal as sets (restated from
`CommonSquares.lean`). -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- A facet (a face of rank `5 = finrank E`) of a full-dimensional `X` is a proper face. -/
private theorem coe_ne_of_rank_eq_five (hfull : FullDim X) (h5 : finrank ℝ E = 5) {G : Face X}
    (hG : G.rank = 5) : (G : Set E) ≠ X := by
  intro hGX
  have hne : (G : Set E).Nonempty := by rw [hGX]; exact hfull.nonempty
  rw [Face.rank_eq_finrank_vectorSpan_add_one G hne, hGX, ← direction_affineSpan, hfull,
    AffineSubspace.direction_top, finrank_top] at hG
  omega

/-- The vertices of a face `K ≤ L` are vertices of `L` (restated from `CommonSquares.lean`). -/
private theorem extremePoints_subset_of_le {K L : Face X} (hKL : K ≤ L) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (L : Set E) := fun x hx ↦ by
  have hx' := Set.ext_iff.1 K.isFaceOf.extremePoints_eq x |>.1 hx
  exact Set.ext_iff.1 L.isFaceOf.extremePoints_eq x |>.2 ⟨hKL hx'.1, hx'.2⟩

/-- The vertices of the intersection of two faces are their common vertices. -/
private theorem extremePoints_inter_face (K L : Face X) :
    extremePoints ℝ ((K : Set E) ∩ L) = extremePoints ℝ (K : Set E) ∩ extremePoints ℝ (L : Set E) :=
  K.isFaceOf.extremePoints_inter L.isFaceOf

/-- Type A tetrahedra (b) in a face `F` of type `A`, for faces of `X`: a ridge `R ≤ F` with
six vertices and a ridge `T ≤ F` with four vertices have exactly three common vertices. The faces of
`X` in `F` are faces of the polytope `F` (`Face.exists_ofFace_eq`). -/
private theorem ncard_extremePoints_inter_of_typeA (hX : PolytopeSet X) {F R T : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) (hRF : R ≤ F) (hT : T.rank = 4)
    (hT4 : (extremePoints ℝ (T : Set E)).ncard = 4) (hTF : T ≤ F) :
    (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (T : Set E)).ncard = 3 := by
  rw [← extremePoints_inter_face]
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq F R hRF
  obtain ⟨T', rfl⟩ := Face.exists_ofFace_eq F T hTF
  exact (CombEquiv.typeA_tetrahedra (F.isFaceOf.polytopeSet hX) hA).2 R' T' hR hR6 hT hT4

namespace CentralAt

/-! ### (a): the tetrahedral neighbour is a new node -/

/-- **Tetra neighbours (a)**: let `F` be a source, `T` a ridge of `F` with four vertices and
`H ≠ F` the facet through `T`. Then `{H, -H} ≠ {F, -F}` (`H ≠ -F` by `ridge_neighbour_ne_neg`), and
`{H, -H}` is not a prism neighbour of `{F, -F}`: such a neighbour is the node of the facet `G ≠ F`
through a ridge `R` of `F` with six vertices (`isPrismAdjacent_mk_iff`), `R` meets `T` in three
vertices (`CombEquiv.typeA_tetrahedra` (b) in `F`), and `ridge_neighbour_ne` gives `G ≠ ±H`.
`f₀ X = 18` is not used. -/
theorem mk_ne_and_not_isPrismAdjacent_of_tetraRidge (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F T H : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hT : T.rank = 4) (hT4 : (extremePoints ℝ (T : Set E)).ncard = 4) (hTF : T ≤ F)
    (hH : H.rank = 5) (hTH : T ≤ H) (hHF : H ≠ F) :
    (Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ : AntipodalPairs X 5) ≠ Quotient.mk _ ⟨F, hF⟩ ∧
      ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) (Quotient.mk _ ⟨H, hH⟩) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases coe_eq_or_eq_neg h with h | h
    · exact hHF (SetLike.coe_set_eq.1 h)
    · exact hc.ridge_neighbour_ne_neg hfull (by omega) (hF.trans h5.symm) (by rw [h5]; omega) hTF
        hTH h
  · obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, hGH⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 h
    have h3 := ncard_extremePoints_inter_of_typeA hX hA hR hR6 hRF hT hT4 hTF
    obtain ⟨x, hx⟩ : (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (T : Set E)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hRT : R ≠ T := fun h ↦ by rw [h, hT4] at hR6; omega
    have hne := hc.ridge_neighbour_ne hX hfull (F := F) (R := R) (R' := T) (G := G.val) (G' := H)
      (hF.trans h5.symm) (G.property.trans h5.symm) (hH.trans h5.symm) (by rw [h5]; omega)
      (by rw [h5]; omega) hRT ⟨x, extremePoints_subset hx.1, extremePoints_subset hx.2⟩ hRF hTF
      hRG hTH hGF hHF
    rcases coe_eq_or_eq_neg hGH with h' | h'
    · exact hne.1 h'
    · exact hne.2 h'

/-! ### (b): disjoint prism-neighbour sets across a tetrahedral ridge -/

/-- **Tetra neighbours (b)**: let `F` be a source, `T` a ridge of `F` with four vertices
and `H ≠ F` the facet through `T`, and suppose `H` is a source too and `f₀ X = 18`. Then no node `ν`
is a prism neighbour of both `{F, -F}` and `{H, -H}`.

By `isPrismAdjacent_mk_iff`, `ν = {N, -N}` with a ridge `R ≤ F ∩ N` with six vertices, and a ridge
`R' ≤ H` with six vertices lies in `N` or in `-N`. Write `V(K)` for the vertices of `K`. By
`CombEquiv.typeA_tetrahedra` (b) in `F` and in `H`, `V(R) ∩ V(T)` and `V(R') ∩ V(T)` have three
elements each. If `R' ⊆ -N`, they are disjoint (`N ∩ -N = ∅`) inside the four vertices of `T`. If
`R' ⊆ N`, then `V(R) ∩ V(R') ⊆ V(F ∩ H) = V(T)`, so `V(R) ∪ V(R') ⊆ V(N)` has at least nine
elements, while `2 f₀(N) ≤ 18`; so `V(N) = V(R) ∪ V(R')` and the vertex `y` of `T` outside `R` lies
outside `R'` too. Neither `y` nor `-y` is a vertex of `N` (`F` and `H` contain `y` and no antipodal
pair), against `V(N) ∪ -V(N) = V(X)`. -/
theorem not_isPrismAdjacent_of_tetraRidge (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F T H : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hT : T.rank = 4)
    (hT4 : (extremePoints ℝ (T : Set E)).ncard = 4) (hTF : T ≤ F) (hH : H.rank = 5)
    (hTH : T ≤ H) (hHF : H ≠ F)
    (hA' : CombEquiv (H : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {ν : AntipodalPairs X 5}
    (h : IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν) :
    ¬ IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩) ν := by
  intro h'
  obtain ⟨R, N, hR, hRF, hR6, hRN, -, rfl⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 h
  obtain ⟨R', G', hR', hR'H, hR'6, hR'G', -, hG'⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 hH _).1 h'
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have h3 := ncard_extremePoints_inter_of_typeA hX hA hR hR6 hRF hT hT4 hTF
  have h3' := ncard_extremePoints_inter_of_typeA hX hA' hR' hR'6 hR'H hT hT4 hTH
  have hNX := coe_ne_of_rank_eq_five hfull h5 N.property
  rcases coe_eq_or_eq_neg hG' with hN | hN
  · -- `R' ⊆ N`: the nine-vertex cap
    have hR'N : (R' : Set E) ⊆ N.val := by
      have : (R' : Set E) ⊆ G'.val := hR'G'
      rwa [hN] at this
    have hFH : (F : Set E) ∩ H = T :=
      Face.coe_inter_eq_of_rank_eq_add_one hX hTF hTH (by omega) (by omega) hHF.symm
    have ht : extremePoints ℝ (T : Set E) =
        extremePoints ℝ (F : Set E) ∩ extremePoints ℝ (H : Set E) := by
      rw [← extremePoints_inter_face, hFH]
    have hcap : extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (R' : Set E) ⊆
        extremePoints ℝ (T : Set E) := fun x hx ↦ by
      rw [ht]
      exact ⟨extremePoints_subset_of_le hRF hx.1, extremePoints_subset_of_le hR'H hx.2⟩
    have hRT : extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (R' : Set E) ⊆
        extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (T : Set E) := fun x hx ↦ ⟨hx.1, hcap hx⟩
    have hR'T : extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (R' : Set E) ⊆
        extremePoints ℝ (R' : Set E) ∩ extremePoints ℝ (T : Set E) := fun x hx ↦ ⟨hx.2, hcap hx⟩
    have hle3 := ncard_le_ncard hRT ((hfin R).inter_of_left _)
    have hun := ncard_union_add_ncard_inter _ _ (hfin R) (hfin R')
    have hsubN : extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E) ⊆
        extremePoints ℝ (N.val : Set E) :=
      union_subset (extremePoints_subset_of_le hRN) (extremePoints_subset_of_le hR'N)
    have hN9 : 2 * (extremePoints ℝ (N.val : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
      two_mul_ncard_extremePoints_le_of_isFaceOf hX hc N.val.isFaceOf hNX
    have hleN := ncard_le_ncard hsubN (hfin N.val)
    rw [hR6, hR'6] at hun
    rw [h18] at hN9
    have hVN := eq_of_subset_of_ncard_le hsubN (by omega) (hfin N.val)
    have hRT' := eq_of_subset_of_ncard_le hRT (by omega) ((hfin R).inter_of_left _)
    have hR'T' := eq_of_subset_of_ncard_le hR'T (by omega) ((hfin R').inter_of_left _)
    -- the vertex `y` of `T` outside `R`
    obtain ⟨y, hyT, hyRT⟩ := exists_mem_notMem_of_ncard_lt_ncard
      (s := extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (T : Set E))
      (t := extremePoints ℝ (T : Set E)) (by omega)
      ((hfin R).inter_of_left _)
    have hyR : y ∉ extremePoints ℝ (R : Set E) := fun hy ↦ hyRT ⟨hy, hyT⟩
    have hyR' : y ∉ extremePoints ℝ (R' : Set E) := fun hy ↦ by
      have : y ∈ extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (R' : Set E) := by
        rw [hR'T']; exact ⟨hy, hyT⟩
      exact hyR this.1
    have hyN : y ∉ extremePoints ℝ (N.val : Set E) := by
      rw [← hVN]; rintro (hy | hy); exacts [hyR hy, hyR' hy]
    have hyN' : -y ∉ extremePoints ℝ (N.val : Set E) := by
      rw [← hVN]
      rintro (hy | hy)
      · exact coe_ne_of_rank_eq_five hfull h5 hF (hc.eq_of_mem_of_neg_mem F.isFaceOf
          (hTF (extremePoints_subset hyT)) (hRF (extremePoints_subset hy)))
      · exact coe_ne_of_rank_eq_five hfull h5 hH (hc.eq_of_mem_of_neg_mem H.isFaceOf
          (hTH (extremePoints_subset hyT)) (hR'H (extremePoints_subset hy)))
    -- `V(N) ∪ -V(N) = V(X)`
    have hcard : (extremePoints ℝ (N.val : Set E) ∪ -extremePoints ℝ (N.val : Set E)).ncard =
        2 * (extremePoints ℝ (N.val : Set E)).ncard :=
      ncard_extremePoints_union_neg_of_isFaceOf hX hc N.val.isFaceOf hNX
    have hcover : extremePoints ℝ (N.val : Set E) ∪ -extremePoints ℝ (N.val : Set E) =
        extremePoints ℝ X :=
      eq_of_subset_of_ncard_le (extremePoints_union_neg_subset_of_isFaceOf hc N.val.isFaceOf)
        (by omega) hX.extremePoints_finite
    have hyX : y ∈ extremePoints ℝ X :=
      extremePoints_union_neg_subset_of_isFaceOf hc T.isFaceOf (Or.inl hyT)
    rw [← hcover] at hyX
    rcases hyX with hy | hy
    exacts [hyN hy, hyN' hy]
  · -- `R' ⊆ -N`: two disjoint triples among the four vertices of `T`
    have hdisj : Disjoint (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (T : Set E))
        (extremePoints ℝ (R' : Set E) ∩ extremePoints ℝ (T : Set E)) := by
      refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
      have : x ∈ (N.val : Set E) ∩ -(N.val : Set E) :=
        ⟨hRN (extremePoints_subset hx.1), hN ▸ hR'G' (extremePoints_subset hx'.1)⟩
      exact (hc.inter_neg_eq_empty N.val.isFaceOf hNX).subset this
    have hle := ncard_le_ncard (union_subset (inter_subset_right (s := extremePoints ℝ (R : Set E)))
      (inter_subset_right (s := extremePoints ℝ (R' : Set E)))) (hfin T)
    rw [ncard_union_eq hdisj ((hfin R).inter_of_left _) ((hfin R').inter_of_left _), h3, h3',
      hT4] at hle
    omega

end CentralAt

end KalaiD5
