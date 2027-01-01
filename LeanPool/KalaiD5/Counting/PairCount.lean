/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Euler
public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Geometry.VertexStar
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Pairs of vertices in no common proper face: the smallest face of a vertex pair

Let `H` be a polytope. Pairs are counted as ordered pairs, so no division occurs; all arithmetic
after a subtraction is in `ℤ`, and signs are `(-1) ^ (rank + k + 1)` with `finrank ℝ (vectorSpan
ℝ H)
= k + 2`. For a face `X` of `H` write `n X` for the number of vertices of the polytope `X` and `e X`
for the number of its faces of rank `2`; the ordered count of non-edge vertex pairs of `X` is
`n X * (n X - 1) - 2 * e X`.
* `PolytopeSet.exists_isLeast_face` (clause (a)): the faces of `H` containing two points `x, y ∈ H`
  have a least element `J(x, y)`, namely one of minimal rank, since the intersection of two faces
  is a face (`IsFaceOf.inter`) and rank is strictly monotone.
* `Face.two_le_rank_of_isLeast`, `Face.rank_eq_two_iff_isEdge_of_isLeast` and
  `Face.coe_eq_segment_of_isLeast`: for distinct vertices `x, y`, `2 ≤ rk J(x, y)`, and
  `rk J(x, y) = 2` iff `[x, y]` is an edge, in which case `J(x, y) = [x, y]`.
* `PolytopeSet.ncard_noncofacial_eq_finsum` (clause (b)): the ordered pairs of distinct vertices
  lying in no common proper face are counted by the signed sum of the non-edge counts of the faces
  of rank at least `3`. Each non-edge pair `(x, y)` is counted in the faces `X` with
  `J(x, y) ≤ X`, whose signed count vanishes unless `J(x, y) = H`
  (`PolytopeSet.finsum_Icc_neg_one_pow_rank`).
* `PolytopeSet.ncard_noncofacial_eq_of_finrank_eq_four` (clause (c)): for `dim H = 4` the faces
  of rank at least `3` are `H`, its facets and its `2`-faces.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Set E}

/-! ### Clause (a): the smallest face containing two points -/

namespace PolytopeSet

/-- The faces of a polytope `H` containing two points `x, y ∈ H` have a
least element `J(x, y)`. -/
theorem exists_isLeast_face (hH : PolytopeSet H) {x y : E} (hx : x ∈ H) (hy : y ∈ H) :
    ∃ J : Face H, IsLeast {G : Face H | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} J := by
  have := hH.finite_face
  set S : Set (Face H) := {G | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} with hS
  have hTop : (⟨H, IsFaceOf.self hH.convex⟩ : Face H) ∈ S := ⟨hx, hy⟩
  obtain ⟨J, hJS, hJmin⟩ := Set.exists_min_image S Face.rank (Set.toFinite S) ⟨_, hTop⟩
  refine ⟨J, hJS, fun G hG ↦ ?_⟩
  let K : Face H := ⟨(J : Set E) ∩ G, J.isFaceOf.inter G.isFaceOf⟩
  have hKS : K ∈ S := ⟨⟨hJS.1, hG.1⟩, hJS.2, hG.2⟩
  have hKJ : K ≤ J := inter_subset_left
  have hJK : J ≤ K := by
    by_contra hnot
    have hlt : K < J := lt_of_le_of_ne hKJ fun h ↦ hnot h.symm.le
    exact absurd (hJmin K hKS) (not_le.2 (Face.rank_strictMono hH hlt))
  exact fun z hz ↦ (hJK hz).2

end PolytopeSet

namespace Face

/-- A face containing two distinct points has rank at least `2`: it is neither empty nor a vertex.
-/
theorem two_le_rank_of_isLeast (hH : PolytopeSet H) {x y : E} (_hx : x ∈ extremePoints ℝ H)
    (_hy : y ∈ extremePoints ℝ H) (hxy : x ≠ y) {J : Face H}
    (hJ : IsLeast {G : Face H | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} J) : 2 ≤ J.rank := by
  have h0 : J.rank ≠ 0 := fun h ↦ by simpa [(rank_eq_zero_iff J).1 h] using hJ.1.1
  have h1 : J.rank ≠ 1 := fun h ↦ by
    obtain ⟨v, -, hv⟩ := (rank_eq_one_iff hH J).1 h
    have hxv := hv ▸ hJ.1.1
    have hyv := hv ▸ hJ.1.2
    exact hxy ((mem_singleton_iff.1 hxv).trans (mem_singleton_iff.1 hyv).symm)
  omega

/-- If the smallest face `J(x, y)` of two vertices `x ≠ y` has rank `2`, it is the segment
`[x, y]`. -/
theorem coe_eq_segment_of_isLeast (hH : PolytopeSet H) {x y : E} (hx : x ∈ extremePoints ℝ H)
    (hy : y ∈ extremePoints ℝ H) (hxy : x ≠ y) {J : Face H}
    (hJ : IsLeast {G : Face H | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} J) (h2 : J.rank = 2) :
    (J : Set E) = segment ℝ x y := by
  obtain ⟨v, hv, w, hw, hvw, hJvw⟩ := (rank_eq_two_iff hH J).1 h2
  have hJpoly : PolytopeSet (J : Set E) := J.isFaceOf.polytopeSet hH
  have hext : extremePoints ℝ (J : Set E) = (J : Set E) ∩ extremePoints ℝ H :=
    J.isFaceOf.extremePoints_eq
  have hV : extremePoints ℝ (J : Set E) = {v, w} := by
    rw [hJvw, extremePoints_segment]
  have hxV : x ∈ extremePoints ℝ (J : Set E) := hext ▸ ⟨hJ.1.1, hx⟩
  have hyV : y ∈ extremePoints ℝ (J : Set E) := hext ▸ ⟨hJ.1.2, hy⟩
  rw [hV] at hxV hyV
  rw [hJvw]
  rcases hxV with rfl | hxw <;> rcases hyV with rfl | hyw
  · exact absurd rfl hxy
  · rw [mem_singleton_iff.1 hyw]
  · rw [mem_singleton_iff.1 hxw, segment_symm]
  · exact absurd ((mem_singleton_iff.1 hxw).trans (mem_singleton_iff.1 hyw).symm) hxy

/-- For distinct vertices `x, y` of `H`, the smallest face `J(x, y)` containing
both has rank `2` iff `[x, y]` is an edge of `H`. -/
theorem rank_eq_two_iff_isEdge_of_isLeast (hH : PolytopeSet H) {x y : E}
    (hx : x ∈ extremePoints ℝ H) (hy : y ∈ extremePoints ℝ H) (hxy : x ≠ y) {J : Face H}
    (hJ : IsLeast {G : Face H | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} J) :
    J.rank = 2 ↔ IsEdge H x y := by
  refine ⟨fun h2 ↦ ⟨J, h2, coe_eq_segment_of_isLeast hH hx hy hxy hJ h2⟩, fun hE ↦ ?_⟩
  obtain ⟨G, hG2, hGseg⟩ := hE
  have hGS : G ∈ {G : Face H | x ∈ (G : Set E) ∧ y ∈ (G : Set E)} :=
    ⟨hGseg ▸ left_mem_segment ℝ x y, hGseg ▸ right_mem_segment ℝ x y⟩
  have hJG : J ≤ G := hJ.2 hGS
  have hle := two_le_rank_of_isLeast hH hx hy hxy hJ
  have hge := (rank_strictMono hH).monotone hJG
  have hJG' : J = G := by
    by_contra hne
    have := rank_strictMono hH (lt_of_le_of_ne hJG hne)
    omega
  rw [hJG', hG2]

end Face

/-! ### The non-edge pairs of a face -/

namespace PolytopeSet

private theorem ncard_offDiag_add {α : Type*} {S : Set α} (hS : S.Finite) :
    S.offDiag.ncard + S.ncard = S.ncard * S.ncard := by
  have h := Finset.offDiag_card hS.toFinset
  have h1 : S.offDiag = ↑hS.toFinset.offDiag := by
    rw [Finset.coe_offDiag, hS.coe_toFinset]
  rw [h1, Set.ncard_coe_finset, ← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset] at *
  have := Nat.le_mul_self S.ncard
  omega

/-- The ordered pairs of distinct vertices of a face `X` of `H` that do not span an edge of `H`
number `n (n - 1) - 2 e`, with `n` the number of vertices and `e` the number of edges of the
polytope `X` (the count `M(X)`, doubled). -/
private theorem ncard_nonedge_face (hH : PolytopeSet H) (X : Face H) :
    ({p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ¬ IsEdge H p.1 p.2 ∧ p.1 ∈ (X : Set E) ∧ p.2 ∈ (X : Set E)}.ncard : ℤ) =
      ((extremePoints ℝ (X : Set E)).ncard : ℤ) * (((extremePoints ℝ (X : Set E)).ncard : ℤ) - 1) -
        2 * (Nat.card {G : Face (X : Set E) // G.rank = 2} : ℤ) := by
  have hXp : PolytopeSet (X : Set E) := X.isFaceOf.polytopeSet hH
  have hVf := hXp.extremePoints_finite
  have hext : extremePoints ℝ (X : Set E) = (X : Set E) ∩ extremePoints ℝ H :=
    X.isFaceOf.extremePoints_eq
  have hoff : (extremePoints ℝ (X : Set E)).offDiag.Finite := hVf.offDiag
  have hunion : (extremePoints ℝ (X : Set E)).offDiag =
      {p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ¬ IsEdge H p.1 p.2 ∧ p.1 ∈ (X : Set E) ∧ p.2 ∈ (X : Set E)} ∪
      {p : E × E | IsEdge (X : Set E) p.1 p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_offDiag, Set.mem_union, Set.mem_ofPred_eq, hext, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨hxX, hxH⟩, ⟨hyX, hyH⟩, hxy⟩
      by_cases h : IsEdge H x y
      · exact Or.inr ((isEdge_face_iff X hxX hyX).2 h)
      · exact Or.inl ⟨hxH, hyH, hxy, h, hxX, hyX⟩
    · rintro (⟨hxH, hyH, hxy, -, hxX, hyX⟩ | h)
      · exact ⟨⟨hxX, hxH⟩, ⟨hyX, hyH⟩, hxy⟩
      · have h1 := h.mem_extremePoints_right
        have h2 := h.symm.mem_extremePoints_right
        rw [hext] at h1 h2
        exact ⟨h2, h1, (isEdge_iff_isFaceOf_segment.1 h).1⟩
  have hdisj : Disjoint
      {p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ¬ IsEdge H p.1 p.2 ∧ p.1 ∈ (X : Set E) ∧ p.2 ∈ (X : Set E)}
      {p : E × E | IsEdge (X : Set E) p.1 p.2} :=
    Set.disjoint_left.2 fun p hp hq ↦
      hp.2.2.2.1 ((isEdge_face_iff X hp.2.2.2.2.1 hp.2.2.2.2.2).1 hq)
  have hA := hoff.subset (hunion ▸ Set.subset_union_left)
  have hB := hoff.subset (hunion ▸ Set.subset_union_right)
  have h1 := ncard_offDiag_add hVf
  rw [hunion, Set.ncard_union_eq hdisj hA hB, ncard_isEdge_pairs hXp] at h1
  have h2 : (({p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ¬ IsEdge H p.1 p.2 ∧ p.1 ∈ (X : Set E) ∧ p.2 ∈ (X : Set E)}.ncard : ℕ) : ℤ) +
      2 * (Nat.card {G : Face (X : Set E) // G.rank = 2} : ℤ) +
      ((extremePoints ℝ (X : Set E)).ncard : ℤ) =
      ((extremePoints ℝ (X : Set E)).ncard : ℤ) * ((extremePoints ℝ (X : Set E)).ncard : ℤ) := by
    exact_mod_cast h1
  linarith

/-! ### Exchanging the order of summation -/

open Classical in
/-- A non-edge pair `(x, y)` of vertices is counted once in `∑ (-1) ^ (rk X + k + 1)`, over the
faces `X` of rank at least `3` containing both, if no proper face contains both, and zero times
otherwise: the faces containing `x, y` form the interval `[J(x, y), H]`. -/
private theorem finsum_sign_mem_eq (hH : PolytopeSet H) {k : ℕ}
    (hk : finrank ℝ (vectorSpan ℝ H) = k + 2) {x y : E} (hx : x ∈ extremePoints ℝ H)
    (hy : y ∈ extremePoints ℝ H) (hxy : x ≠ y) (hne : ¬ IsEdge H x y) :
    ∑ᶠ X : {X : Face H // 3 ≤ X.rank},
        (-1 : ℤ) ^ (X.val.rank + k + 1) * (if x ∈ (X.val : Set E) ∧
            y ∈ (X.val : Set E) then 1 else 0) =
      if ∀ G : Face H, x ∈ (G : Set E) → y ∈ (G : Set E) → (G : Set E) = H then 1 else 0 := by
  have := hH.finite_face
  have := Fintype.ofFinite (Face H)
  obtain ⟨J, hJ⟩ := hH.exists_isLeast_face (extremePoints_subset hx) (extremePoints_subset hy)
  set T : Face H := ⟨H, IsFaceOf.self hH.convex⟩ with hT
  have hHne : H.Nonempty := ⟨x, extremePoints_subset hx⟩
  have hTrank : T.rank = k + 3 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hHne]
    exact congrArg (· + 1) hk
  have hJ3 : 3 ≤ J.rank := by
    have h2 := Face.two_le_rank_of_isLeast hH hx hy hxy hJ
    have h2' : J.rank ≠ 2 := fun h ↦ hne ((Face.rank_eq_two_iff_isEdge_of_isLeast hH hx hy hxy
      hJ).1 h)
    omega
  have hJle : ∀ X : Face H, J ≤ X ↔ x ∈ (X : Set E) ∧ y ∈ (X : Set E) := fun X ↦
    ⟨fun h ↦ ⟨h hJ.1.1, h hJ.1.2⟩, fun h ↦ hJ.2 h⟩
  rw [finsum_subtype_eq_finsum_cond (f := fun X : Face H ↦
    (-1 : ℤ) ^ (X.rank + k + 1) * (if x ∈ (X : Set E) ∧ y ∈ (X : Set E) then 1 else 0))
    (fun X : Face H ↦ 3 ≤ X.rank)]
  have hcongr : ∑ᶠ (X : Face H) (_ : 3 ≤ X.rank),
      (-1 : ℤ) ^ (X.rank + k + 1) * (if x ∈ (X : Set E) ∧ y ∈ (X : Set E) then 1 else 0) =
      ∑ᶠ (X : Face H) (_ : X ∈ Set.Icc J T), (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ X.rank := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ 3 ≤ X.rank)
      (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ X ∈ Set.Icc J T)
      (fun {_} _ ↦ by simp), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hJX : J ≤ X
    · have hXT : X ≤ T := fun z hz ↦ X.isFaceOf.isExtreme.subset hz
      have h3 : 3 ≤ X.rank := hJ3.trans ((Face.rank_strictMono hH).monotone hJX)
      have hI : X ∈ Set.Icc J T := ⟨hJX, hXT⟩
      have hxyX := (hJle X).1 hJX
      simp only [h3, hI, hxyX, and_self, ↓reduceIte, mul_one, ← pow_add]
      congr 1
      omega
    · have hxyX : ¬ (x ∈ (X : Set E) ∧ y ∈ (X : Set E)) := fun h ↦ hJX ((hJle X).2 h)
      have hI : X ∉ Set.Icc J T := fun h ↦ hJX h.1
      rw [show (if x ∈ (X : Set E) ∧ y ∈ (X : Set E) then (1 : ℤ) else 0) = 0 from
        ite_eq_right_iff.2 fun h ↦ absurd h hxyX]
      simp [hI]
  rw [hcongr]
  have hmem : (∀ G : Face H, x ∈ (G : Set E) → y ∈ (G : Set E) → (G : Set E) = H) ↔ J = T := by
    constructor
    · intro h
      exact SetLike.coe_injective (h J hJ.1.1 hJ.1.2)
    · rintro rfl G hxG hyG
      exact Subset.antisymm G.isFaceOf.isExtreme.subset (hJ.2 ⟨hxG, hyG⟩)
  simp only [hmem]
  rcases eq_or_lt_of_le (show J ≤ T from fun z hz ↦ J.isFaceOf.isExtreme.subset hz) with rfl | hlt
  · simp only [↓reduceIte, Set.Icc_self, finsum_mem_singleton, hTrank, ← pow_add]
    exact (show Even (k + 1 + (k + 3)) from ⟨k + 2, by ring⟩).neg_one_pow
  · simp only [hlt.ne, ↓reduceIte]
    rw [← mul_finsum_mem, hH.finsum_Icc_neg_one_pow_rank hlt, mul_zero]

/-! ### Clause (b): the vertex form -/

open Classical in
/-- The vertex form, with ordered pairs: for a polytope `H` with
`dim H = k + 2`, the ordered pairs of distinct vertices lying in no common proper face number
`∑ (-1) ^ (rk X + k + 1) (n X (n X - 1) - 2 e X)`, summed over the faces `X` of rank at least `3`,
where `n X` and `e X` are the numbers of vertices and of edges of `X`. -/
theorem ncard_noncofacial_eq_finsum (hH : PolytopeSet H) {k : ℕ}
    (hk : finrank ℝ (vectorSpan ℝ H) = k + 2) :
    (({p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ∀ G : Face H, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = H}.ncard : ℕ) : ℤ) =
      ∑ᶠ X : {X : Face H // 3 ≤ X.rank}, (-1 : ℤ) ^ (X.val.rank + k + 1) *
        (((extremePoints ℝ (X.val : Set E)).ncard : ℤ) *
            (((extremePoints ℝ (X.val : Set E)).ncard : ℤ) - 1) -
          2 * (Nat.card {G : Face (X.val : Set E) // G.rank = 2} : ℤ)) := by
  have := hH.finite_face
  have := Fintype.ofFinite (Face H)
  have hV := hH.extremePoints_finite
  have hNfin : {p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
      ¬ IsEdge H p.1 p.2}.Finite :=
    (hV.prod hV).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  set Nf := hNfin.toFinset with hNf
  have hmemN : ∀ p : E × E, p ∈ Nf ↔ p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧
      p.1 ≠ p.2 ∧ ¬ IsEdge H p.1 p.2 := fun p ↦ by simp [hNf]
  -- the count for one face, as a sum over the non-edge pairs
  have hface : ∀ X : Face H,
      (((extremePoints ℝ (X : Set E)).ncard : ℤ) * (((extremePoints ℝ (X : Set E)).ncard : ℤ) - 1) -
        2 * (Nat.card {G : Face (X : Set E) // G.rank = 2} : ℤ)) =
      ∑ p ∈ Nf, if p.1 ∈ (X : Set E) ∧ p.2 ∈ (X : Set E) then (1 : ℤ) else 0 := by
    intro X
    rw [← ncard_nonedge_face hH X, ← Finset.natCast_card_filter]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.coe_filter, hmemN, Set.mem_ofPred_eq]
    tauto
  -- the pairs in no common proper face
  have hPeq : {p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ∀ G : Face H, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = H} =
      ↑(Nf.filter fun p ↦ ∀ G : Face H, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = H)
        := by
    ext p
    simp only [Finset.coe_filter, hmemN, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3, fun hE ↦ ?_⟩, h4⟩, fun ⟨⟨h1, h2, h3, _⟩, h4⟩ ↦
      ⟨h1, h2, h3, h4⟩⟩
    obtain ⟨G, hG2, hGseg⟩ := hE
    have hGH := h4 G (hGseg ▸ left_mem_segment ℝ _ _) (hGseg ▸ right_mem_segment ℝ _ _)
    have hHne : H.Nonempty := ⟨p.1, extremePoints_subset h1⟩
    have := (Face.coe_eq_iff_rank_eq hH hHne G).1 hGH
    omega
  rw [hPeq, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  simp only [hface, Finset.mul_sum]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := (hmemN p).1 hp
  have := finsum_sign_mem_eq hH hk h1 h2 h3 h4
  rw [finsum_eq_sum_of_fintype] at this
  convert this.symm using 1
  congr

/-! ### Clause (c): dimension four -/

open Classical in
/-- Dimension four, with ordered pairs: for a `4`-polytope `H`, the ordered
pairs of distinct vertices in no common proper face number `M(H) - ∑_K M(K) + ∑_T M(T)`, the sums
over the facets `K` (rank `4`) and the `2`-faces `T` (rank `3`), where `M(X) = n X (n X - 1) -
2 e X` is the ordered count of non-edge vertex pairs of the face `X`. -/
theorem ncard_noncofacial_eq_of_finrank_eq_four (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) :
    (({p : E × E | p.1 ∈ extremePoints ℝ H ∧ p.2 ∈ extremePoints ℝ H ∧ p.1 ≠ p.2 ∧
        ∀ G : Face H, p.1 ∈ (G : Set E) → p.2 ∈ (G : Set E) → (G : Set E) = H}.ncard : ℕ) : ℤ) =
      (((extremePoints ℝ H).ncard : ℤ) * (((extremePoints ℝ H).ncard : ℤ) - 1) -
          2 * (Nat.card {G : Face H // G.rank = 2} : ℤ)) -
        ∑ᶠ K : {K : Face H // K.rank = 4},
          (((extremePoints ℝ (K.val : Set E)).ncard : ℤ) *
              (((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 1) -
            2 * (Nat.card {G : Face (K.val : Set E) // G.rank = 2} : ℤ)) +
        ∑ᶠ T : {T : Face H // T.rank = 3},
          (((extremePoints ℝ (T.val : Set E)).ncard : ℤ) *
              (((extremePoints ℝ (T.val : Set E)).ncard : ℤ) - 1) -
            2 * (Nat.card {G : Face (T.val : Set E) // G.rank = 2} : ℤ)) := by
  have := hH.finite_face
  have := Fintype.ofFinite (Face H)
  rw [hH.ncard_noncofacial_eq_finsum (k := 2) (by omega)]
  set M : Face H → ℤ := fun X ↦ ((extremePoints ℝ (X : Set E)).ncard : ℤ) *
      (((extremePoints ℝ (X : Set E)).ncard : ℤ) - 1) -
        2 * (Nat.card {G : Face (X : Set E) // G.rank = 2} : ℤ) with hM
  set T : Face H := ⟨H, IsFaceOf.self hH.convex⟩ with hT
  have hne : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, vectorSpan_empty, finrank_bot] at h4
    omega
  have hTrank : T.rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hne]
    change finrank ℝ (vectorSpan ℝ H) + 1 = 5
    omega
  have hle : ∀ X : Face H, X.rank ≤ 5 := fun X ↦ hTrank ▸ Face.rank_le_rank_self hH X
  have hr5 : ∀ X : Face H, X.rank = 5 ↔ X = T := fun X ↦ by
    rw [← hTrank]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have := (Face.coe_eq_iff_rank_eq hH hne X).2 (by rw [h4]; omega)
    exact SetLike.coe_injective this
  -- split the sum over the faces of rank at least `3` by rank
  have hsplit : ∑ᶠ X : {X : Face H // 3 ≤ X.rank}, (-1 : ℤ) ^ (X.val.rank + 2 + 1) * M X.val =
      (∑ᶠ X : {X : Face H // X.rank = 5}, M X.val) -
        ∑ᶠ X : {X : Face H // X.rank = 4}, M X.val + ∑ᶠ X : {X : Face H // X.rank =
            3}, M X.val := by
    rw [finsum_subtype_eq_finsum_cond (f := fun X : Face H ↦ (-1 : ℤ) ^ (X.rank + 2 + 1) * M X)
      (fun X : Face H ↦ 3 ≤ X.rank), finsum_subtype_eq_finsum_cond (f := M)
      (fun X : Face H ↦ X.rank = 5), finsum_subtype_eq_finsum_cond (f := M)
      (fun X : Face H ↦ X.rank = 4), finsum_subtype_eq_finsum_cond (f := M)
      (fun X : Face H ↦ X.rank = 3)]
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ 3 ≤ X.rank)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ X.rank = 5)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ X.rank = 4)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun X : Face H ↦ X.rank = 3)
        (fun {_} _ ↦ by simp)]
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have := hle X
    by_cases h5 : X.rank = 5
    · simp [h5]
    by_cases h4' : X.rank = 4
    · simp [h4']
    by_cases h3 : X.rank = 3
    · simp [h3]
    have : ¬ 3 ≤ X.rank := by omega
    simp [h5, h4', h3, this]
  rw [hsplit]
  have h5 : ∑ᶠ X : {X : Face H // X.rank = 5}, M X.val = M T := by
    rw [finsum_eq_single _ ⟨T, hTrank⟩]
    · rintro ⟨X, hX⟩ hne'
      exact absurd (Subtype.ext ((hr5 X).1 hX)) hne'
  rw [h5]
  rfl

end PolytopeSet

end KalaiD5
