/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.FaceCovers

/-!
# Restriction of complementary simplex facets to a facet

This is a
general fact about a polytope `X` of dimension `d ≥ 3` with `2 d` vertices, with no dimension-five
argument. Write `V(F)` for `extremePoints ℝ (F : Set E)`. A *complementary pair* of simplex facets
is written out as hypotheses: two facets (faces of rank `d`) with `d` vertices each and disjoint
vertex sets, so that `V(X) = V(S) ⊔ V(S')`. A facet `R` with `2 d - 2` vertices is written
`V(R).ncard + 2 = 2 * d`, and `d - 1` as `_ + 1 = d`, so no natural subtraction occurs.

* `PolytopeSet.exists_complementary_restriction` (a): neither `S` nor `S'` is `R`, and `S ∩ R`,
  `S' ∩ R` are faces `T`, `T'` of `R` of rank `d - 1`, each with `d - 1` vertices and with disjoint
  vertex sets. Each is a proper face of the simplex `S` with `V(T) = V(S) ∩ V(R)`
  (`IsFaceOf.extremePoints_inter`, `Face.extremePoints_ssubset_of_lt`), so has at most `d - 1`
  vertices, and the two together partition the `2 d - 2` vertices of `R`; a face of the simplex `S`
  has rank-many vertices (`ncard_extremePoints_face_eq_rank`).
* `PolytopeSet.sym2_eq_of_complementary_of_inter_eq` (b): the unordered pair `s(S ∩ R, S' ∩ R)`
  determines `s(S, S')`. The ridge `S ∩ R` lies below the facets `R`, `S` and no third facet
  (`PolytopeSet.eq_or_eq_of_ridge_le`, in `Counting/FlagFibres.lean`), then `Sym2.eq_iff`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E}

/-- A vertex of a face `G` of `X` is a vertex of `X`. -/
private theorem extremePoints_face_subset (G : Face X) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  exact inter_subset_right

/-- A facet `S` of `X` with `d` vertices, other than the facet `R`, meets `R` in a face `T` of `R`
whose vertices are the common vertices, fewer than `d` of them, and whose rank is its number of
vertices (as a face of the simplex `S`). -/
private theorem exists_face_inter_of_ne (hX : PolytopeSet X) {d : ℕ} (hd : 0 < d)
    {R S : Face X} (hR : R.rank = d) (hS : S.rank = d)
    (hSn : (extremePoints ℝ (S : Set E)).ncard = d) (hne : S ≠ R) :
    ∃ T : Face (R : Set E), (T : Set E) = (S : Set E) ∩ R ∧
      (extremePoints ℝ (T : Set E)).ncard < d ∧
      extremePoints ℝ (T : Set E) = extremePoints ℝ (S : Set E) ∩ extremePoints ℝ (R : Set E) ∧
      T.rank = (extremePoints ℝ (T : Set E)).ncard := by
  have hSp : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet hX
  have hK : IsFaceOf ((S : Set E) ∩ R) X := S.isFaceOf.inter R.isFaceOf
  let K : Face X := ⟨(S : Set E) ∩ R, hK⟩
  have hKS : K < S := lt_of_le_of_ne (fun _ h ↦ h.1) fun h ↦ hne <| by
    have hSR : S ≤ R := fun z hz ↦ by
      have : z ∈ (K : Set E) := by rw [h]; exact hz
      exact this.2
    exact hSR.lt_or_eq.resolve_left fun hlt ↦ by
      have := Face.rank_strictMono hX hlt
      omega
  have hV : extremePoints ℝ (K : Set E) =
      extremePoints ℝ (S : Set E) ∩ extremePoints ℝ (R : Set E) :=
    S.isFaceOf.extremePoints_inter R.isFaceOf
  let T : Face (R : Set E) := ⟨(S : Set E) ∩ R, hK.of_subset R.isFaceOf inter_subset_right⟩
  let T' : Face (S : Set E) := ⟨(S : Set E) ∩ R, hK.of_subset S.isFaceOf inter_subset_left⟩
  have hSne : (S : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := extremePoints ℝ (S : Set E)) (by omega)
    exact ⟨x, extremePoints_subset hx⟩
  have hSn' : (extremePoints ℝ (S : Set E)).ncard = finrank ℝ (vectorSpan ℝ (S : Set E)) + 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one S hSne
    omega
  refine ⟨T, rfl, ?_, hV, ?_⟩
  · exact (ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hKS)
      hSp.extremePoints_finite).trans_eq hSn
  · exact (hSp.ncard_extremePoints_face_eq_rank hSn' T').symm

/-- The ridge `S ∩ R` of `X` (with `d = k + 2`) lies below the facets `R`, `S` and `S₂`, so
`S₂ = S` as soon as `S₂ ≠ R` and `S₂ ∩ R = S ∩ R`. -/
private theorem eq_of_inter_eq (hX : PolytopeSet X) {k : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = k + 2) {R S S₂ C : Face X} (hR : R.rank = k + 2)
    (hS : S.rank = k + 2) (hS₂ : S₂.rank = k + 2) (hSR : S ≠ R) (hS₂R : S₂ ≠ R)
    (hC : C.rank = k + 1) (hCc : (C : Set E) = (S : Set E) ∩ R)
    (h : (S₂ : Set E) ∩ R = (S : Set E) ∩ R) : S₂ = S := by
  refine (eq_or_eq_of_ridge_le hX hd hC hR hS hSR.symm ?_ ?_ hS₂ ?_).resolve_left hS₂R
  · exact fun z hz ↦ ((hCc ▸ hz : z ∈ (S : Set E) ∩ R)).2
  · exact fun z hz ↦ ((hCc ▸ hz : z ∈ (S : Set E) ∩ R)).1
  · exact fun z hz ↦ (h.symm ▸ (hCc ▸ hz : z ∈ (S : Set E) ∩ R) : z ∈ (S₂ : Set E) ∩ R).1

/-- **Restriction of a complementary pair**: let
`X` have dimension `d ≥ 3` and `2 d` vertices, let `R` be a facet with `2 d - 2` vertices, and let
`S`, `S'` be facets with `d` vertices each and disjoint vertex sets. Then `S, S' ≠ R`, and `S ∩ R`,
`S' ∩ R` are faces of `R` of rank `d - 1` with `d - 1` vertices each, and with disjoint vertex
sets. Here `d - 1` is written `_ + 1 = d`. -/
theorem exists_complementary_restriction {X : Set E} (hX : PolytopeSet X) {d : ℕ} (hd : 3 ≤ d)
    (hdim : finrank ℝ (vectorSpan ℝ X) = d) (hn : (extremePoints ℝ X).ncard = 2 * d)
    {R S S' : Face X} (hR : R.rank = d)
    (hRn : (extremePoints ℝ (R : Set E)).ncard + 2 = 2 * d)
    (hS : S.rank = d) (hSn : (extremePoints ℝ (S : Set E)).ncard = d)
    (hS' : S'.rank = d) (hS'n : (extremePoints ℝ (S' : Set E)).ncard = d)
    (hdisj : Disjoint (extremePoints ℝ (S : Set E)) (extremePoints ℝ (S' : Set E))) :
    S ≠ R ∧ S' ≠ R ∧ ∃ T T' : Face (R : Set E),
      (T : Set E) = (S : Set E) ∩ R ∧ (T' : Set E) = (S' : Set E) ∩ R ∧
      T.rank + 1 = d ∧ T'.rank + 1 = d ∧
      (extremePoints ℝ (T : Set E)).ncard + 1 = d ∧
      (extremePoints ℝ (T' : Set E)).ncard + 1 = d ∧
      Disjoint (extremePoints ℝ (T : Set E)) (extremePoints ℝ (T' : Set E)) := by
  have hSR : S ≠ R := by
    rintro rfl
    omega
  have hSR' : S' ≠ R := by
    rintro rfl
    omega
  obtain ⟨T, hTc, hTlt, hTV, hTr⟩ := exists_face_inter_of_ne hX (by omega) hR hS hSn hSR
  obtain ⟨T', hTc', hTlt', hTV', hTr'⟩ := exists_face_inter_of_ne hX (by omega) hR hS' hS'n hSR'
  have hSp : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet hX
  have hSp' : PolytopeSet (S' : Set E) := S'.isFaceOf.polytopeSet hX
  -- the vertices of `X` are those of `S` and of `S'`
  have hunion : extremePoints ℝ (S : Set E) ∪ extremePoints ℝ (S' : Set E) =
      extremePoints ℝ X := by
    refine eq_of_subset_of_ncard_le (union_subset (extremePoints_face_subset S)
      (extremePoints_face_subset S')) ?_ hX.extremePoints_finite
    rw [ncard_union_eq hdisj hSp.extremePoints_finite hSp'.extremePoints_finite, hSn, hS'n, hn]
    omega
  -- hence those of `R` are split between `S ∩ R` and `S' ∩ R`
  have hdisj' : Disjoint (extremePoints ℝ (S : Set E) ∩ extremePoints ℝ (R : Set E))
      (extremePoints ℝ (S' : Set E) ∩ extremePoints ℝ (R : Set E)) :=
    hdisj.mono inter_subset_left inter_subset_left
  have hRV : extremePoints ℝ (R : Set E) =
      (extremePoints ℝ (S : Set E) ∩ extremePoints ℝ (R : Set E)) ∪
        (extremePoints ℝ (S' : Set E) ∩ extremePoints ℝ (R : Set E)) := by
    rw [← union_inter_distrib_right, hunion]
    exact (inter_eq_right.2 (extremePoints_face_subset R)).symm
  have hcard := ncard_union_eq hdisj'
    (hSp.extremePoints_finite.subset inter_subset_left)
    (hSp'.extremePoints_finite.subset inter_subset_left)
  rw [← hRV, ← hTV, ← hTV'] at hcard
  refine ⟨hSR, hSR', T, T', hTc, hTc', by omega, by omega, by omega, by omega, ?_⟩
  rw [hTV, hTV']
  exact hdisj'

/-- **The restricted pair determines the pair**:
under the hypotheses of `exists_complementary_restriction` for two complementary pairs
`(S₁, S₁')` and `(S₂, S₂')`, if the unordered pairs `s(S₁ ∩ R, S₁' ∩ R)` and
`s(S₂ ∩ R, S₂' ∩ R)` of restrictions are equal, so are `s(S₁, S₁')` and `s(S₂, S₂')`. The ridge
`Sᵢ ∩ R` lies below exactly two facets, `R` and `Sᵢ` (`eq_or_eq_of_ridge_le`). -/
theorem sym2_eq_of_complementary_of_inter_eq {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : 3 ≤ d) (hdim : finrank ℝ (vectorSpan ℝ X) = d)
    (hn : (extremePoints ℝ X).ncard = 2 * d) {R S₁ S₁' S₂ S₂' : Face X} (hR : R.rank = d)
    (hRn : (extremePoints ℝ (R : Set E)).ncard + 2 = 2 * d)
    (hS₁ : S₁.rank = d ∧ (extremePoints ℝ (S₁ : Set E)).ncard = d)
    (hS₁' : S₁'.rank = d ∧ (extremePoints ℝ (S₁' : Set E)).ncard = d)
    (hS₂ : S₂.rank = d ∧ (extremePoints ℝ (S₂ : Set E)).ncard = d)
    (hS₂' : S₂'.rank = d ∧ (extremePoints ℝ (S₂' : Set E)).ncard = d)
    (hd₁ : Disjoint (extremePoints ℝ (S₁ : Set E)) (extremePoints ℝ (S₁' : Set E)))
    (hd₂ : Disjoint (extremePoints ℝ (S₂ : Set E)) (extremePoints ℝ (S₂' : Set E)))
    (h : s((S₁ : Set E) ∩ R, (S₁' : Set E) ∩ R) = s((S₂ : Set E) ∩ R, (S₂' : Set E) ∩ R)) :
    s(S₁, S₁') = s(S₂, S₂') := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  obtain rfl : d = k + 2 := by omega
  obtain ⟨h₁, h₁', T₁, T₁', hT₁, hT₁', hr₁, hr₁', -⟩ :=
    exists_complementary_restriction hX hd hdim hn hR hRn hS₁.1 hS₁.2 hS₁'.1 hS₁'.2 hd₁
  obtain ⟨h₂, h₂', -⟩ :=
    exists_complementary_restriction hX hd hdim hn hR hRn hS₂.1 hS₂.2 hS₂'.1 hS₂'.2 hd₂
  -- the two restrictions of the first pair, as faces of `X` of rank `k + 1`
  have hC₁ : (⟨(S₁ : Set E) ∩ R, S₁.isFaceOf.inter R.isFaceOf⟩ : Face X).rank = k + 1 := by
    rw [Face.rank_eq_of_coe_eq (L := T₁) hT₁.symm]
    omega
  have hC₁' : (⟨(S₁' : Set E) ∩ R, S₁'.isFaceOf.inter R.isFaceOf⟩ : Face X).rank = k + 1 := by
    rw [Face.rank_eq_of_coe_eq (L := T₁') hT₁'.symm]
    omega
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨(eq_of_inter_eq hX hdim hR hS₁.1 hS₂.1 h₁ h₂ hC₁ rfl ha.symm).symm,
      (eq_of_inter_eq hX hdim hR hS₁'.1 hS₂'.1 h₁' h₂' hC₁' rfl hb.symm).symm⟩
  · exact Or.inr ⟨(eq_of_inter_eq hX hdim hR hS₁.1 hS₂'.1 h₁ h₂' hC₁ rfl ha.symm).symm,
      (eq_of_inter_eq hX hdim hR hS₁'.1 hS₂.1 h₁' h₂ hC₁' rfl hb.symm).symm⟩

end PolytopeSet

end KalaiD5
