/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareStructureAux
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# Four square pyramids on seven vertices: the bases, the pyramids and four nonedges

Setting: `X` is a polytope of dimension `4` with seven vertices and exactly four facets of kind S
(five vertices and eight edges), and every facet has kind T (four vertices) or S. Write `V(F)` for
`extremePoints ℝ (F : Set E)` and `x ∼ y` for `IsEdge X x y`. The public result is
`PolytopeSet.exists_fourSquarePyramid_bases`: the vertices can be labelled
`A, x₀, x₁, B, y₀, y₁, w` (labels `0, …, 6`) so that `C = {B, y₀, y₁, w}` and
`C' = {A, x₀, x₁, w}` are squares of `X`, the four facets `C ⊔ {xᵢ}` and `C' ⊔ {yⱼ}` exist,
`w ≁ A`, `w ≁ B`, `x₀ ≁ x₁`, `y₀ ≁ y₁`, and `B ∼ y₀`, `B ∼ y₁`.

* Step 0 (`exists_square_le`, `eq_of_square_le`, `exists_mate`): a facet `Q` of kind S has exactly
  one square (`exists_unique_square_of_eight`), a face of `X` of rank `3`; it lies in exactly
  two facets, `Q` and its mate `Q*` (`natCard_facets_ge_ridge`, `eq_or_eq_of_ridge_le`); `Q*` has
  more vertices than the square (`Face.extremePoints_ssubset_of_lt`), so it has kind S. Pick `Q₀` of
  kind S with square `C` and mate `Q₁`, and, by `hS`, a third facet `Q₂` of kind S. It does not
  contain `C`, so its square `C'` is not `C`, and the mate `Q₃` of `Q₂` through `C'` is neither
  `Q₀` nor `Q₁` (a facet of kind S has only one square).
* Step 1 (`exists_apex_labels`, `insert_sdiff_insert`, `sdiff_extremePoints_ne`): Step 0 of
  the paired square covers lemma (`exists_extremePoints_eq_insert`) gives `V(Qᵢ) = V(C) ⊔ {xᵢ}`,
  `V(X) = V(C) ⊔ {A, x₀, x₁}`, and likewise `V(Q₂₊ⱼ) = V(C') ⊔ {yⱼ}`, `V(X) = V(C') ⊔ {B, y₀, y₁}`.
  The omitted pairs `{A, x₁}, {A, x₀}, {B, y₁}, {B, y₀}` of the four facets are distinct
  (`PolytopeSet.eq_of_extremePoints_eq`), and no omitted pair meets two others
  (`inter_eq_empty_of_mem_omittedPairs`), so `{A, x₀, x₁}` and `{B, y₀, y₁}` are disjoint.
  Hence `B, y₀, y₁ ∈ V(C)` and `A, x₀, x₁ ∈ V(C')`; the fourth vertices of `C` and `C'` agree, `w`.
* Step 2 (`square_diagonals`): `w ∼ xᵢ` and `w ∼ yⱼ` are apex edges
  (`isEdge_of_extremePoints_eq_insert`). In the polygon `C'` every vertex has exactly two
  neighbours (`natCard_polygon_edges_mem`, F4), and these are its neighbours in `X` inside `V(C')`
  (`isEdge_face_iff`, F1): so `w ≁ A`, `A ∼ x₀, x₁` and `x₀ ≁ x₁`; likewise in `C`, `w ≁ B`,
  `B ∼ y₀, y₁` and `y₀ ≁ y₁`.

Only `hS` (at least three facets of kind S) and `hTS` are used; there is no nonpyramidality
hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Finite-set helpers -/

/-- Three distinct points of a set with four elements leave a fourth `w`: `S = {a, b, c, w}`. -/
private theorem exists_eq_insert_of_ncard_eq_four {α : Type*} {S : Set α} (hS : S.ncard = 4)
    {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ w ∈ S, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ S = {a, b, c, w} := by
  have hfin : S.Finite := finite_of_ncard_ne_zero (by omega)
  obtain ⟨w, hwS, hw⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := {a, b, c}) (t := S)
    (by rw [ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, hS]; norm_num)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
  obtain ⟨hwa, hwb, hwc⟩ := hw
  refine ⟨w, hwS, hwa, hwb, hwc, ?_⟩
  symm
  refine eq_of_subset_of_ncard_le (insert_subset ha (insert_subset hb (insert_subset hc
    (singleton_subset_iff.2 hwS)))) ?_ hfin
  rw [hS, ncard_insert_of_notMem (by simp [hab, hac, Ne.symm hwa]),
    ncard_insert_of_notMem (by simp [hbc, Ne.symm hwb]), ncard_pair (Ne.symm hwc)]

/-- A point of `insert a (insert b (insert c S))` other than `a, b, c` lies in `S`. -/
private theorem mem_of_mem_insert_of_ne {α : Type*} {S : Set α} {a b c z : α}
    (hz : z ∈ insert a (insert b (insert c S))) (ha : z ≠ a) (hb : z ≠ b) (hc : z ≠ c) :
    z ∈ S := by
  simp only [mem_insert_iff] at hz
  rcases hz with h | h | h | h
  exacts [absurd h ha, absurd h hb, absurd h hc, h]

/-- Two disjoint pairs have distinct elements. -/
private theorem ne_of_pair_inter_eq_empty {α : Type*} {a b c d : α}
    (h : ({a, b} ∩ {c, d} : Set α) = ∅) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have key : ∀ z, z ∈ ({a, b} : Set α) → z ∈ ({c, d} : Set α) → False := fun z h₁ h₂ ↦ by
    have : z ∈ ({a, b} ∩ {c, d} : Set α) := ⟨h₁, h₂⟩
    rwa [h] at this
  exact ⟨fun e ↦ key a (by simp) (by simp [e]), fun e ↦ key a (by simp) (by simp [e]),
    fun e ↦ key b (by simp) (by simp [e]), fun e ↦ key b (by simp) (by simp [e])⟩

/-- **Step 1**, the omitted pair of a pyramid: in `{a, b, c} ⊔ V`, removing `{b} ⊔ V` leaves
`{a, c}`. -/
private theorem insert_sdiff_insert {α : Type*} {V : Set α} {a b c : α} (ha : a ∉ V)
    (hc : c ∉ V) (hab : a ≠ b) (hcb : c ≠ b) :
    insert a (insert b (insert c V)) \ insert b V = {a, c} := by
  ext z
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨h | h | h | h, hzb, hzV⟩
    exacts [Or.inl h, absurd h hzb, Or.inr h, absurd h hzV]
  · rintro (rfl | rfl)
    exacts [⟨Or.inl rfl, hab, ha⟩, ⟨Or.inr (Or.inr (Or.inl rfl)), hcb, hc⟩]

/-! ### Faces -/

/-- The vertices of a face of `X` are vertices of `X`. -/
private theorem extremePoints_face_subset' (G : Face X) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X :=
  G.isFaceOf.isExtreme.extremePoints_subset_extremePoints

/-- **Step 1**: distinct faces of a polytope omit distinct sets of vertices, since a face is the
convex hull of its vertices (`PolytopeSet.eq_of_extremePoints_eq`). -/
private theorem sdiff_extremePoints_ne (hX : PolytopeSet X) {Q Q' : Face X} (h : Q ≠ Q') :
    extremePoints ℝ X \ extremePoints ℝ (Q : Set E) ≠
      extremePoints ℝ X \ extremePoints ℝ (Q' : Set E) := by
  intro he
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have hQ'p : PolytopeSet (Q' : Set E) := Q'.isFaceOf.polytopeSet hX
  refine h (SetLike.coe_injective (hQp.eq_of_extremePoints_eq hQ'p ?_))
  rw [← sdiff_sdiff_cancel_left (extremePoints_face_subset' Q),
    ← sdiff_sdiff_cancel_left (extremePoints_face_subset' Q'), he]

/-! ### Step 0: the bases pair the pyramids -/

/-- **Step 0**, the base: a facet `Q` of kind S (rank `4`, five vertices, eight edges) contains a
square of `X`, a face `C ≤ Q` of rank `3` with four vertices (`exists_unique_square_of_eight`,
`Face.ofFace`). -/
private theorem exists_square_le (hX : PolytopeSet X) {Q : Face X} (hQ : Q.rank = 4)
    (h5 : (extremePoints ℝ (Q : Set E)).ncard = 5)
    (h8 : Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8) :
    ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ C ≤ Q := by
  obtain ⟨B, hB, -⟩ := exists_unique_square_of_eight (Q.isFaceOf.polytopeSet hX)
    (Q.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ) h5 h8
  exact ⟨Q.ofFace B, hB.1, hB.2, fun _ hx ↦ B.isFaceOf.isExtreme.subset hx⟩

/-- **Step 0**, the base is unique: a facet `Q` of kind S contains only one square of `X`
(`exists_unique_square_of_eight`, applied to the squares as faces of `Q`). -/
private theorem eq_of_square_le (hX : PolytopeSet X) {Q C C' : Face X} (hQ : Q.rank = 4)
    (h5 : (extremePoints ℝ (Q : Set E)).ncard = 5)
    (h8 : Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCQ : C ≤ Q) (hC' : C'.rank = 3)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4) (hC'Q : C' ≤ Q) : C = C' := by
  obtain ⟨B, -, hB⟩ := exists_unique_square_of_eight (Q.isFaceOf.polytopeSet hX)
    (Q.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ) h5 h8
  have h₁ := hB ⟨C, C.isFaceOf.of_subset Q.isFaceOf hCQ⟩ ⟨hC, hC4⟩
  have h₂ := hB ⟨C', C'.isFaceOf.of_subset Q.isFaceOf hC'Q⟩ ⟨hC', hC'4⟩
  exact SetLike.coe_injective
    (congrArg (fun F : Face (Q : Set E) ↦ (F : Set E)) (h₁.trans h₂.symm))

/-- **Step 0**, the mate: a square `C ≤ Q` of `X` below a facet `Q` lies in exactly one other facet
`Q'` (`natCard_facets_ge_ridge`, `eq_or_eq_of_ridge_le`), and `Q'` has kind S: it has more vertices
than `C` (`Face.extremePoints_ssubset_of_lt`), and every facet has kind T or S. -/
private theorem exists_mate (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hTS : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 8))
    {Q C : Face X} (hQ : Q.rank = 4) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCQ : C ≤ Q) :
    ∃ Q' : Face X, Q'.rank = 4 ∧ Q' ≠ Q ∧ C ≤ Q' ∧ (extremePoints ℝ (Q' : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q' : Set E) // K.rank = 2} = 8 ∧
      ∀ R : Face X, R.rank = 4 → C ≤ R → R = Q ∨ R = Q' := by
  obtain ⟨⟨Q', hCQ', hQ'⟩, hne, -⟩ := (Nat.card_eq_two_iff' (⟨Q, hCQ, hQ⟩ :
    {F : Face X // C ≤ F ∧ F.rank = 2 + 2})).1 (hX.natCard_facets_ge_ridge (k := 2) h4 C hC)
  have hQ'4 : Q'.rank = 4 := hQ'
  have hne' : Q' ≠ Q := fun h ↦ hne (Subtype.ext h)
  have hlt : C < Q' := lt_of_le_of_ne hCQ' fun h ↦ by rw [h] at hC; omega
  have := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt)
    (Q'.isFaceOf.polytopeSet hX).extremePoints_finite
  obtain ⟨h5, h8⟩ := (hTS Q' hQ'4).resolve_left (by omega)
  exact ⟨Q', hQ'4, hne', hCQ', h5, h8, fun R hR hCR ↦
    eq_or_eq_of_ridge_le hX (k := 2) h4 hC hQ hQ'4 hne'.symm hCQ hCQ' hR hCR⟩

/-! ### Step 1: the labels over one base -/

/-- **Step 1**, the labels over one base (Step 0 of the paired square covers lemma): two distinct
facets `Q₀, Q₁` with five vertices over a common square `C` of a polytope with seven vertices have
`V(Qᵢ) = V(C) ⊔ {xᵢ}` with `x₀ ≠ x₁` (`exists_extremePoints_eq_insert`,
`PolytopeSet.eq_of_extremePoints_eq`), and `V(X) = V(C) ⊔ {a, x₀, x₁}` for one further vertex
`a`. -/
private theorem exists_apex_labels (hX : PolytopeSet X) (h7 : (extremePoints ℝ X).ncard = 7)
    {Q₀ Q₁ C : Face X} (hC : C.rank = 3) (h₀ : (extremePoints ℝ (Q₀ : Set E)).ncard = 5)
    (h₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hQ₀ : Q₀.rank = 4) (hQ₁ : Q₁.rank = 4)
    (hCQ₀ : C ≤ Q₀) (hCQ₁ : C ≤ Q₁) (hne : Q₀ ≠ Q₁) :
    ∃ x₀ x₁ a : E, x₀ ∉ (C : Set E) ∧ x₁ ∉ (C : Set E) ∧ a ∉ extremePoints ℝ (C : Set E) ∧
      x₀ ≠ x₁ ∧ a ≠ x₀ ∧ a ≠ x₁ ∧
      extremePoints ℝ (Q₀ : Set E) = insert x₀ (extremePoints ℝ (C : Set E)) ∧
      extremePoints ℝ (Q₁ : Set E) = insert x₁ (extremePoints ℝ (C : Set E)) ∧
      extremePoints ℝ X = insert a (insert x₀ (insert x₁ (extremePoints ℝ (C : Set E)))) := by
  have hVC : (extremePoints ℝ (C : Set E)).Finite :=
    (C.isFaceOf.polytopeSet hX).extremePoints_finite
  have hlt₀ : C < Q₀ := lt_of_le_of_ne hCQ₀ fun h ↦ by rw [h] at hC; omega
  have hlt₁ : C < Q₁ := lt_of_le_of_ne hCQ₁ fun h ↦ by rw [h] at hC; omega
  obtain ⟨x₀, hx₀X, hx₀C, hQ₀V⟩ := exists_extremePoints_eq_insert hX hlt₀ (by rw [h₀, hC4])
  obtain ⟨x₁, hx₁X, hx₁C, hQ₁V⟩ := exists_extremePoints_eq_insert hX hlt₁ (by rw [h₁, hC4])
  have hQ₀p : PolytopeSet (Q₀ : Set E) := Q₀.isFaceOf.polytopeSet hX
  have hQ₁p : PolytopeSet (Q₁ : Set E) := Q₁.isFaceOf.polytopeSet hX
  have hx01 : x₀ ≠ x₁ := fun h ↦ hne <| SetLike.coe_injective <|
    hQ₀p.eq_of_extremePoints_eq hQ₁p (by rw [hQ₀V, hQ₁V, h])
  have hx₀C' : x₀ ∉ extremePoints ℝ (C : Set E) := fun h ↦ hx₀C (extremePoints_subset h)
  have hx₁C' : x₁ ∉ extremePoints ℝ (C : Set E) := fun h ↦ hx₁C (extremePoints_subset h)
  have h6 : (insert x₀ (insert x₁ (extremePoints ℝ (C : Set E)))).ncard = 6 := by
    rw [ncard_insert_of_notMem (by simp [hx01, hx₀C']) (hVC.insert x₁),
      ncard_insert_of_notMem hx₁C' hVC, hC4]
  obtain ⟨a, haX, ha⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := insert x₀ (insert x₁ (extremePoints ℝ (C : Set E)))) (t := extremePoints ℝ X)
    (by rw [h6, h7]; norm_num) ((hVC.insert x₁).insert x₀)
  simp only [mem_insert_iff, not_or] at ha
  obtain ⟨hax₀, hax₁, haC⟩ := ha
  refine ⟨x₀, x₁, a, hx₀C, hx₁C, haC, hx01, hax₀, hax₁, hQ₀V, hQ₁V, ?_⟩
  symm
  refine eq_of_subset_of_ncard_le (insert_subset haX (insert_subset hx₀X
    (insert_subset hx₁X (extremePoints_face_subset' C)))) ?_ hX.extremePoints_finite
  rw [ncard_insert_of_notMem (by simp [hax₀, hax₁, haC]) ((hVC.insert x₁).insert x₀), h6, h7]

/-! ### Step 2: the diagonals of a square -/

/-- (F4) Every vertex of a polygon `C` (a face of `X` of rank `3`) has exactly two neighbours in
`C` (`natCard_polygon_edges_mem`). -/
private theorem ncard_isEdge_face (hX : PolytopeSet X) {C : Face X} (hC : C.rank = 3) {t : E}
    (ht : t ∈ extremePoints ℝ (C : Set E)) : {u | IsEdge (C : Set E) t u}.ncard = 2 := by
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  rw [← hCp.natCard_edges_mem_eq_ncard_isEdge ht]
  exact hCp.natCard_polygon_edges_mem (Face.finrank_vectorSpan_of_rank_eq_add_one C hC) ht

/-- A vertex `t` of a polygon `C` of `X` is adjacent in `X` to at most two vertices of `C` (F4 with
F1, `isEdge_face_iff`). -/
private theorem false_of_three_isEdge (hX : PolytopeSet X) {C : Face X} (hC : C.rank = 3)
    {t a b c : E} (ht : t ∈ extremePoints ℝ (C : Set E)) (ha : a ∈ extremePoints ℝ (C : Set E))
    (hb : b ∈ extremePoints ℝ (C : Set E)) (hc : c ∈ extremePoints ℝ (C : Set E)) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (eta : IsEdge X t a) (etb : IsEdge X t b)
    (etc : IsEdge X t c) : False := by
  have hCp : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have e : ∀ u ∈ extremePoints ℝ (C : Set E), IsEdge X t u → IsEdge (C : Set E) t u :=
    fun u hu h ↦ (isEdge_face_iff C (extremePoints_subset ht) (extremePoints_subset hu)).2 h
  have hsub : ({a, b, c} : Set E) ⊆ {u | IsEdge (C : Set E) t u} := by
    rintro u (rfl | rfl | rfl)
    exacts [e _ ha eta, e _ hb etb, e _ hc etc]
  have := ncard_le_ncard hsub
    (hCp.extremePoints_finite.subset fun _ h ↦ h.mem_extremePoints_right)
  rw [ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, ncard_isEdge_face hX hC ht] at this
  omega

/-- **Step 2**, the diagonals of a square: if `V(C) = {s, q, r, p}` for a polygon `C` of `X` and `p`
is adjacent to `q` and `r`, then `[p, s]` and `[q, r]` are not edges of `X`, and `s` is adjacent to
`q` and `r`. Every vertex of the polygon `C` has exactly two neighbours in `C` (F4), and these are
its neighbours in `X` inside `V(C)` (F1). -/
private theorem square_diagonals (hX : PolytopeSet X) {C : Face X} (hC : C.rank = 3)
    {p q r s : E} (hV : extremePoints ℝ (C : Set E) = {s, q, r, p}) (hsq : s ≠ q) (hsr : s ≠ r)
    (hsp : s ≠ p) (hqr : q ≠ r) (hqp : q ≠ p) (hrp : r ≠ p) (hpq : IsEdge X p q)
    (hpr : IsEdge X p r) :
    ¬ IsEdge X p s ∧ IsEdge X s q ∧ IsEdge X s r ∧ ¬ IsEdge X q r := by
  have hp : p ∈ extremePoints ℝ (C : Set E) := by rw [hV]; simp
  have hq : q ∈ extremePoints ℝ (C : Set E) := by rw [hV]; simp
  have hr : r ∈ extremePoints ℝ (C : Set E) := by rw [hV]; simp
  have hs : s ∈ extremePoints ℝ (C : Set E) := by rw [hV]; simp
  have nps : ¬ IsEdge X p s := fun h ↦
    false_of_three_isEdge hX hC hp hq hr hs hqr hsq.symm hsr.symm hpq hpr h
  -- the two neighbours of `s` in `C` are `q` and `r`
  have hN : {u | IsEdge (C : Set E) s u} = {q, r} := by
    refine eq_of_subset_of_ncard_le (fun u hu ↦ ?_) ?_ (toFinite _)
    · have huC : u ∈ extremePoints ℝ (C : Set E) := IsEdge.mem_extremePoints_right hu
      have hsu : s ≠ u := (isEdge_iff_isFaceOf_segment.1 hu).1
      have hsuX : IsEdge X s u :=
        (isEdge_face_iff C (extremePoints_subset hs) (extremePoints_subset huC)).1 hu
      rw [hV] at huC
      simp only [mem_insert_iff, mem_singleton_iff] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact absurd rfl hsu
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ rfl
      · exact absurd hsuX.symm nps
    · rw [ncard_pair hqr, ncard_isEdge_face hX hC hs]
  have esq : IsEdge X s q :=
    (isEdge_face_iff C (extremePoints_subset hs) (extremePoints_subset hq)).1
      (show q ∈ {u | IsEdge (C : Set E) s u} by rw [hN]; exact mem_insert _ _)
  have esr : IsEdge X s r :=
    (isEdge_face_iff C (extremePoints_subset hs) (extremePoints_subset hr)).1
      (show r ∈ {u | IsEdge (C : Set E) s u} by rw [hN]; exact mem_insert_of_mem _ rfl)
  exact ⟨nps, esq, esr, fun h ↦
    false_of_three_isEdge hX hC hq hp hs hr hsp.symm hrp.symm hsr hpq.symm esq.symm h⟩

/-! ### The labelling -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Four square pyramids on seven vertices: the bases** (Steps 0-2 of the proof). Let `X` be a
polytope of dimension `4` with seven vertices, exactly four
facets of kind S (five vertices, eight edges) and every facet of kind T (four vertices) or S. Then
the vertices can be labelled `σ = ![A, x₀, x₁, B, y₀, y₁, w]` so that

* `C₁` with `V(C₁) = {B, y₀, y₁, w}` and `C₂` with `V(C₂) = {A, x₀, x₁, w}` are squares of `X`
  (faces of rank `3`) meeting in `w`;
* the four facets of kind S are present: `V(C₁) ⊔ {xᵢ}` and `V(C₂) ⊔ {yⱼ}` are vertex sets of
  facets;
* the square diagonals `[w, A]`, `[w, B]`, `[x₀, x₁]`, `[y₀, y₁]` are not edges of `X`, and
  `[B, y₀]`, `[B, y₁]` are edges.

There is no nonpyramidality hypothesis; of `hS` the proof uses only that there are at least three
facets of kind S. -/
theorem exists_fourSquarePyramid_bases (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hS : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = 4)
    (hTS : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 8)) :
    ∃ σ : Fin 7 → E, Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      (∃ C₁ C₂ : Face X, C₁.rank = 3 ∧ C₂.rank = 3 ∧
        extremePoints ℝ (C₁ : Set E) = σ '' ↑({3, 4, 5, 6} : Finset (Fin 7)) ∧
        extremePoints ℝ (C₂ : Set E) = σ '' ↑({0, 1, 2, 6} : Finset (Fin 7))) ∧
      (∀ s ∈ ({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
          Finset (Finset (Fin 7))),
        ∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = σ '' ↑s) ∧
      ¬ IsEdge X (σ 6) (σ 0) ∧ ¬ IsEdge X (σ 6) (σ 3) ∧ ¬ IsEdge X (σ 1) (σ 2) ∧
      ¬ IsEdge X (σ 4) (σ 5) ∧ IsEdge X (σ 3) (σ 4) ∧ IsEdge X (σ 3) (σ 5) := by
  -- Step 0: two facets `Q₀, Q₁` of kind S over a square `C`, two more `Q₂, Q₃` over `C'`
  set 𝒮 : Set (Face X) := {G | G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2} = 8}
  have h𝒮 : 𝒮.ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact hS
  obtain ⟨Q₀, ⟨hQ₀, hQ₀5, hQ₀8⟩, -⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := (∅ : Set (Face X))) (t := 𝒮) (by rw [ncard_empty, h𝒮]; norm_num)
  obtain ⟨C, hC, hC4, hCQ₀⟩ := exists_square_le hX hQ₀ hQ₀5 hQ₀8
  obtain ⟨Q₁, hQ₁, hQ₁₀, hCQ₁, hQ₁5, hQ₁8, hCR⟩ := exists_mate hX h4 hTS hQ₀ hC hC4 hCQ₀
  obtain ⟨Q₂, ⟨hQ₂, hQ₂5, hQ₂8⟩, hQ₂n⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := ({Q₀, Q₁} : Set (Face X))) (t := 𝒮) (by
      have := ncard_insert_le Q₀ {Q₁}
      rw [ncard_singleton] at this
      omega)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hQ₂n
  obtain ⟨hQ₂₀, hQ₂₁⟩ : Q₂ ≠ Q₀ ∧ Q₂ ≠ Q₁ := hQ₂n
  have hCQ₂ : ¬ C ≤ Q₂ := fun h ↦ (hCR Q₂ hQ₂ h).elim hQ₂₀ hQ₂₁
  obtain ⟨C', hC', hC'4, hC'Q₂⟩ := exists_square_le hX hQ₂ hQ₂5 hQ₂8
  obtain ⟨Q₃, hQ₃, hQ₃₂, hC'Q₃, hQ₃5, hQ₃8, -⟩ := exists_mate hX h4 hTS hQ₂ hC' hC'4 hC'Q₂
  have hQ₃₀ : Q₃ ≠ Q₀ := by
    rintro rfl
    have := eq_of_square_le hX hQ₃ hQ₃5 hQ₃8 hC hC4 hCQ₀ hC' hC'4 hC'Q₃
    subst this
    exact hCQ₂ hC'Q₂
  have hQ₃₁ : Q₃ ≠ Q₁ := by
    rintro rfl
    have := eq_of_square_le hX hQ₃ hQ₃5 hQ₃8 hC hC4 hCQ₁ hC' hC'4 hC'Q₃
    subst this
    exact hCQ₂ hC'Q₂
  -- Step 1: the apices over each base
  obtain ⟨x₀, x₁, A, hx₀C, hx₁C, hAC, hx₀₁, hAx₀, hAx₁, hQ₀V, hQ₁V, hXV⟩ :=
    exists_apex_labels hX h7 hC hQ₀5 hQ₁5 hC4 hQ₀ hQ₁ hCQ₀ hCQ₁ hQ₁₀.symm
  obtain ⟨y₀, y₁, B, hy₀C, hy₁C, hBC, hy₀₁, hBy₀, hBy₁, hQ₂V, hQ₃V, hXV'⟩ :=
    exists_apex_labels hX h7 hC' hQ₂5 hQ₃5 hC'4 hQ₂ hQ₃ hC'Q₂ hC'Q₃ hQ₃₂.symm
  have hx₀C' : x₀ ∉ extremePoints ℝ (C : Set E) := fun h ↦ hx₀C (extremePoints_subset h)
  have hx₁C' : x₁ ∉ extremePoints ℝ (C : Set E) := fun h ↦ hx₁C (extremePoints_subset h)
  have hy₀C' : y₀ ∉ extremePoints ℝ (C' : Set E) := fun h ↦ hy₀C (extremePoints_subset h)
  have hy₁C' : y₁ ∉ extremePoints ℝ (C' : Set E) := fun h ↦ hy₁C (extremePoints_subset h)
  -- the omitted pairs `{A, x₁}, {A, x₀}, {B, y₁}, {B, y₀}` of `Q₀, Q₁, Q₂, Q₃`
  have e₀ : extremePoints ℝ X \ extremePoints ℝ (Q₀ : Set E) = {A, x₁} := by
    rw [hXV, hQ₀V]; exact insert_sdiff_insert hAC hx₁C' hAx₀ hx₀₁.symm
  have e₁ : extremePoints ℝ X \ extremePoints ℝ (Q₁ : Set E) = {A, x₀} := by
    rw [hXV, hQ₁V, insert_comm x₀ x₁]; exact insert_sdiff_insert hAC hx₀C' hAx₁ hx₀₁
  have e₂ : extremePoints ℝ X \ extremePoints ℝ (Q₂ : Set E) = {B, y₁} := by
    rw [hXV', hQ₂V]; exact insert_sdiff_insert hBC hy₁C' hBy₀ hy₀₁.symm
  have e₃ : extremePoints ℝ X \ extremePoints ℝ (Q₃ : Set E) = {B, y₀} := by
    rw [hXV', hQ₃V, insert_comm y₀ y₁]; exact insert_sdiff_insert hBC hy₀C' hBy₁ hy₀₁
  have m : ∀ Q : Face X, Q.rank = 4 → (extremePoints ℝ (Q : Set E)).ncard = 5 →
      extremePoints ℝ X \ extremePoints ℝ (Q : Set E) ∈ omittedPairs X :=
    fun Q hQ h5 ↦ ⟨Q, hQ, by rw [h5, h7], rfl⟩
  have n := fun {Q Q' : Face X} (h : Q ≠ Q') ↦ sdiff_extremePoints_ne hX h
  -- no omitted pair meets two others: `{A, x₀, x₁}` and `{B, y₀, y₁}` are disjoint
  have hm₀₁ : ((extremePoints ℝ X \ extremePoints ℝ (Q₀ : Set E)) ∩
      (extremePoints ℝ X \ extremePoints ℝ (Q₁ : Set E))).Nonempty := by
    rw [e₀, e₁]; exact ⟨A, by simp, by simp⟩
  have hm₁₀ : ((extremePoints ℝ X \ extremePoints ℝ (Q₁ : Set E)) ∩
      (extremePoints ℝ X \ extremePoints ℝ (Q₀ : Set E))).Nonempty := by
    rw [e₀, e₁]; exact ⟨A, by simp, by simp⟩
  have d₀₂ := inter_eq_empty_of_mem_omittedPairs hX h4 h7.ge (m Q₀ hQ₀ hQ₀5) (m Q₁ hQ₁ hQ₁5)
    (m Q₂ hQ₂ hQ₂5) (n hQ₁₀.symm) (n hQ₂₀.symm) (n hQ₂₁.symm) hm₀₁
  have d₀₃ := inter_eq_empty_of_mem_omittedPairs hX h4 h7.ge (m Q₀ hQ₀ hQ₀5) (m Q₁ hQ₁ hQ₁5)
    (m Q₃ hQ₃ hQ₃5) (n hQ₁₀.symm) (n hQ₃₀.symm) (n hQ₃₁.symm) hm₀₁
  have d₁₂ := inter_eq_empty_of_mem_omittedPairs hX h4 h7.ge (m Q₁ hQ₁ hQ₁5) (m Q₀ hQ₀ hQ₀5)
    (m Q₂ hQ₂ hQ₂5) (n hQ₁₀) (n hQ₂₁.symm) (n hQ₂₀.symm) hm₁₀
  have d₁₃ := inter_eq_empty_of_mem_omittedPairs hX h4 h7.ge (m Q₁ hQ₁ hQ₁5) (m Q₀ hQ₀ hQ₀5)
    (m Q₃ hQ₃ hQ₃5) (n hQ₁₀) (n hQ₃₁.symm) (n hQ₃₀.symm) hm₁₀
  rw [e₀, e₂] at d₀₂
  rw [e₀, e₃] at d₀₃
  rw [e₁, e₂] at d₁₂
  rw [e₁, e₃] at d₁₃
  obtain ⟨hAB, hAy₁, hx₁B, hx₁y₁⟩ := ne_of_pair_inter_eq_empty d₀₂
  obtain ⟨-, hAy₀, -, hx₁y₀⟩ := ne_of_pair_inter_eq_empty d₀₃
  obtain ⟨-, -, hx₀B, hx₀y₁⟩ := ne_of_pair_inter_eq_empty d₁₂
  obtain ⟨-, -, -, hx₀y₀⟩ := ne_of_pair_inter_eq_empty d₁₃
  -- hence `B, y₀, y₁ ∈ V(C)` and `A, x₀, x₁ ∈ V(C')`, and the fourth vertices agree
  have hXV₀ : ∀ z ∈ extremePoints ℝ X, z ≠ A → z ≠ x₀ → z ≠ x₁ →
      z ∈ extremePoints ℝ (C : Set E) := fun z hz ↦ mem_of_mem_insert_of_ne (hXV ▸ hz)
  have hXV₁ : ∀ z ∈ extremePoints ℝ X, z ≠ B → z ≠ y₀ → z ≠ y₁ →
      z ∈ extremePoints ℝ (C' : Set E) := fun z hz ↦ mem_of_mem_insert_of_ne (hXV' ▸ hz)
  have hBX : B ∈ extremePoints ℝ X := by rw [hXV']; simp
  have hy₀X : y₀ ∈ extremePoints ℝ X := by rw [hXV']; simp
  have hy₁X : y₁ ∈ extremePoints ℝ X := by rw [hXV']; simp
  have hAX : A ∈ extremePoints ℝ X := by rw [hXV]; simp
  have hx₀X : x₀ ∈ extremePoints ℝ X := by rw [hXV]; simp
  have hx₁X : x₁ ∈ extremePoints ℝ X := by rw [hXV]; simp
  obtain ⟨w, hwC, hwB, hwy₀, hwy₁, hCV⟩ := exists_eq_insert_of_ncard_eq_four hC4
    (hXV₀ B hBX (Ne.symm hAB) (Ne.symm hx₀B) (Ne.symm hx₁B))
    (hXV₀ y₀ hy₀X (Ne.symm hAy₀) (Ne.symm hx₀y₀) (Ne.symm hx₁y₀))
    (hXV₀ y₁ hy₁X (Ne.symm hAy₁) (Ne.symm hx₀y₁) (Ne.symm hx₁y₁)) hBy₀ hBy₁ hy₀₁
  obtain ⟨w', hw'C', hw'A, hw'x₀, hw'x₁, hC'V⟩ := exists_eq_insert_of_ncard_eq_four hC'4
    (hXV₁ A hAX hAB hAy₀ hAy₁) (hXV₁ x₀ hx₀X hx₀B hx₀y₀ hx₀y₁)
    (hXV₁ x₁ hx₁X hx₁B hx₁y₀ hx₁y₁) hAx₀ hAx₁ hx₀₁
  have hww' : w = w' := by
    have hwC' := hXV₁ w (extremePoints_face_subset' C hwC) hwB hwy₀ hwy₁
    rw [hC'V] at hwC'
    simp only [mem_insert_iff, mem_singleton_iff] at hwC'
    rcases hwC' with h | h | h | h
    · exact absurd (h ▸ hwC) hAC
    · exact absurd (h ▸ hwC) hx₀C'
    · exact absurd (h ▸ hwC) hx₁C'
    · exact h
  subst hww'
  -- Step 2: the apex edges at `w` and the diagonals of the two squares
  have ex₀ : IsEdge X w x₀ := (isEdge_of_extremePoints_eq_insert hX hCQ₀ hx₀C hQ₀V hwC).symm
  have ex₁ : IsEdge X w x₁ := (isEdge_of_extremePoints_eq_insert hX hCQ₁ hx₁C hQ₁V hwC).symm
  have ey₀ : IsEdge X w y₀ := (isEdge_of_extremePoints_eq_insert hX hC'Q₂ hy₀C hQ₂V hw'C').symm
  have ey₁ : IsEdge X w y₁ := (isEdge_of_extremePoints_eq_insert hX hC'Q₃ hy₁C hQ₃V hw'C').symm
  obtain ⟨nwA, -, -, nx⟩ := square_diagonals hX hC' hC'V hAx₀ hAx₁ (Ne.symm hw'A) hx₀₁
    (Ne.symm hw'x₀) (Ne.symm hw'x₁) ex₀ ex₁
  obtain ⟨nwB, eBy₀, eBy₁, ny⟩ := square_diagonals hX hC hCV hBy₀ hBy₁ (Ne.symm hwB) hy₀₁
    (Ne.symm hwy₀) (Ne.symm hwy₁) ey₀ ey₁
  -- the labelling `σ = ![A, x₀, x₁, B, y₀, y₁, w]`
  refine ⟨![A, x₀, x₁, B, y₀, y₁, w], ?_, ?_, ⟨C, C', hC, hC', ?_, ?_⟩, ?_, nwA, nwB, nx, ny,
    eBy₀, eBy₁⟩
  · rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hAx₀, hAx₁, hAB, hAy₀, hAy₁, Ne.symm hw'A, hx₀₁, hx₀B, hx₀y₀, hx₀y₁,
      Ne.symm hw'x₀, hx₁B, hx₁y₀, hx₁y₁, Ne.symm hw'x₁, hBy₀, hBy₁, Ne.symm hwB, hy₀₁,
      Ne.symm hwy₀, Ne.symm hwy₁]
  · rw [hXV, hCV]
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  · rw [hCV]; simp [Set.image_insert_eq]
  · rw [hC'V]; simp [Set.image_insert_eq]
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨Q₀, hQ₀, by rw [hQ₀V, hCV]; simp [Set.image_insert_eq]⟩
    · exact ⟨Q₁, hQ₁, by rw [hQ₁V, hCV]; simp [Set.image_insert_eq]⟩
    · refine ⟨Q₂, hQ₂, ?_⟩
      rw [hQ₂V, hC'V]
      simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
        Matrix.cons_val]
      rw [insert_comm y₀ A, insert_comm y₀ x₀, insert_comm y₀ x₁]
    · refine ⟨Q₃, hQ₃, ?_⟩
      rw [hQ₃V, hC'V]
      simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
        Matrix.cons_val]
      rw [insert_comm y₁ A, insert_comm y₁ x₀, insert_comm y₁ x₁]

end PolytopeSet

end KalaiD5
