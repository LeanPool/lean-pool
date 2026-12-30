/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Elementary local bounds: the diagonal count and two toric-`g₂` bounds

Write `f_1(X)` for the number of faces of rank `2`, `f_0(X)` for the number of extreme points and
`Δ₂(X) = twoFaceExcess X`. All arithmetic is in `ℤ`.
* `PolytopeSet.twoFaceExcess_nonneg` and `PolytopeSet.four_mul_twoFaceExcess_add_le`: clause (a),
  `4 Δ₂ + 2 f_1 ≤ f_0 (f_0 - 1)`, for every polytope, in every dimension. The diagonals of a face
  `C` of rank `3` (ordered pairs of distinct vertices of `C` that do not span an edge of `X`) are
  `r(r - 1) - 2 r` in number, for `r = f_0(C) ≥ 3`, and `r(r - 3) ≥ 4 (r - 3)`. By
  `Face.eq_of_not_isEdge` the diagonals of distinct faces are distinct, so they inject into the
  ordered pairs of distinct vertices of `X` that are not an edge, of which there are
  `f_0 (f_0 - 1) - 2 f_1`. Ordered pairs are used throughout: the edges of a polytope are counted
  twice by `PolytopeSet.ncard_isEdge_pairs`, from `Face.rank_eq_two_iff`, and the edges of a face
  `C` of rank `3` by `PolytopeSet.natCard_polygon_edges`.
* `PolytopeSet.four_mul_toricG2_le_of_finrank_eq_four` and
  `PolytopeSet.two_mul_toricG2_le_of_finrank_eq_four`: clauses (b) and (d), for a polytope with
  `finrank ℝ (vectorSpan ℝ X) = 4`, from (a) and `toricG2_eq_twoFaceExcess`.

Clause (c) is the existing `PolytopeSet.toricG2_le_of_finrank_eq_four`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Edges as ordered pairs -/

private theorem exists_ends {P : Set E} (hP : PolytopeSet P) (G : {G : Face P // G.rank = 2}) :
    ∃ p : E × E, p.1 ≠ p.2 ∧ ((G.val : Face P) : Set E) = segment ℝ p.1 p.2 := by
  obtain ⟨v, -, w, -, hvw, hG⟩ := (Face.rank_eq_two_iff hP G.val).1 G.property
  exact ⟨(v, w), hvw, hG⟩

/-- The chosen endpoints of an edge (a face of rank `2`) of a polytope. -/
private noncomputable def edgeEnds {P : Set E} (hP : PolytopeSet P)
    (G : {G : Face P // G.rank = 2}) : E × E :=
  (exists_ends hP G).choose

private theorem edgeEnds_spec {P : Set E} (hP : PolytopeSet P) (G : {G : Face P // G.rank = 2}) :
    (edgeEnds hP G).1 ≠ (edgeEnds hP G).2 ∧
      ((G.val : Face P) : Set E) = segment ℝ (edgeEnds hP G).1 (edgeEnds hP G).2 :=
  (exists_ends hP G).choose_spec

/-- The two orientations of the chosen endpoints of an edge. -/
private noncomputable def orientedEnds {P : Set E} (hP : PolytopeSet P)
    (q : {G : Face P // G.rank = 2} × Bool) : E × E :=
  if q.2 then (edgeEnds hP q.1).swap else edgeEnds hP q.1

private theorem orientedEnds_injective {P : Set E} (hP : PolytopeSet P) :
    Function.Injective (orientedEnds hP) := by
  have key : ∀ (G G' : {G : Face P // G.rank = 2}),
      segment ℝ (edgeEnds hP G).1 (edgeEnds hP G).2 =
        segment ℝ (edgeEnds hP G').1 (edgeEnds hP G').2 → G = G' := fun G G' h ↦
    Subtype.ext (SetLike.coe_injective (((edgeEnds_spec hP G).2.trans h).trans
      (edgeEnds_spec hP G').2.symm))
  rintro ⟨G, b⟩ ⟨G', b'⟩ h
  have hne := (edgeEnds_spec hP G).1
  have hne' := (edgeEnds_spec hP G').1
  unfold orientedEnds at h
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Prod.ext_iff, Prod.fst_swap,
      Prod.snd_swap] at h <;> obtain ⟨h1, h2⟩ := h
  · have := key G G' (by rw [h1, h2])
    subst this; rfl
  · have := key G G' (by rw [h1, h2, segment_symm])
    subst this
    exact absurd h1 hne
  · have := key G G' (by rw [← h1, ← h2, segment_symm])
    subst this
    exact absurd h1.symm hne
  · have := key G G' (by rw [← h1, ← h2])
    subst this; rfl

private theorem range_orientedEnds {P : Set E} (hP : PolytopeSet P) :
    Set.range (orientedEnds hP) = {p : E × E | IsEdge P p.1 p.2} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨G, b⟩, h⟩
    have hG : IsEdge P (edgeEnds hP G).1 (edgeEnds hP G).2 :=
      ⟨G.val, G.property, (edgeEnds_spec hP G).2⟩
    unfold orientedEnds at h
    change IsEdge P x y
    cases b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Prod.ext_iff, Prod.fst_swap,
        Prod.snd_swap] at h <;> obtain ⟨h1, h2⟩ := h
    · rw [← h1, ← h2]
      exact hG
    · rw [← h1, ← h2]
      exact hG.symm
  · intro h
    obtain ⟨G, hG, hseg⟩ := h
    let G' : {G : Face P // G.rank = 2} := ⟨G, hG⟩
    rcases Sym2.eq_iff.1 (sym2_eq_of_segment_eq (hseg.symm.trans (edgeEnds_spec hP G').2)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(G', false), ?_⟩
      simp only [orientedEnds, Bool.false_eq_true, ite_false]
      exact Prod.ext h1.symm h2.symm
    · refine ⟨(G', true), ?_⟩
      simp only [orientedEnds, ite_true]
      exact Prod.ext h1.symm h2.symm

/-- **Edges counted as ordered pairs**: the ordered pairs `(x, y)` with `[x, y]` an edge of a
polytope `P` are twice as many as the faces of rank `2`. This is the ordered form of the
unordered count `PolytopeSet.ncard_edgeBars`; the ordered form is what the diagonal count of
`four_mul_twoFaceExcess_add_le` uses. -/
theorem ncard_isEdge_pairs {P : Set E} (hP : PolytopeSet P) :
    {p : E × E | IsEdge P p.1 p.2}.ncard = 2 * Nat.card {G : Face P // G.rank = 2} := by
  have := hP.finite_face
  rw [← range_orientedEnds hP, Set.ncard_range_of_injective (orientedEnds_injective hP),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

/-! ### Diagonals -/

/-- The ordered pairs of distinct points of `S` that do not span an edge of `X`. -/
private def nonEdgePairs (X S : Set E) : Set (E × E) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ IsEdge X p.1 p.2}

/-- The ordered pairs of points of `S` that span an edge of `X`. -/
private def edgePairs (X S : Set E) : Set (E × E) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ IsEdge X p.1 p.2}

private theorem ncard_offDiag_add {α : Type*} {S : Set α} (hS : S.Finite) :
    S.offDiag.ncard + S.ncard = S.ncard * S.ncard := by
  have h := Finset.offDiag_card hS.toFinset
  have h1 : S.offDiag = ↑hS.toFinset.offDiag := by
    rw [Finset.coe_offDiag, hS.coe_toFinset]
  rw [h1, Set.ncard_coe_finset, ← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset] at *
  have := Nat.le_mul_self S.ncard
  omega

/-- Ordered pairs of distinct points of a finite set `S` split into edge and non-edge pairs. -/
private theorem ncard_nonEdgePairs_add_ncard_edgePairs (X : Set E) {S : Set E} (hS : S.Finite) :
    (nonEdgePairs X S).ncard + (edgePairs X S).ncard + S.ncard = S.ncard * S.ncard := by
  have hfin : S.offDiag.Finite := hS.offDiag
  have hunion : S.offDiag = nonEdgePairs X S ∪ edgePairs X S := by
    ext p
    simp only [Set.mem_offDiag, nonEdgePairs, edgePairs, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : IsEdge X p.1 p.2
      · exact Or.inr ⟨h1, h2, h⟩
      · exact Or.inl ⟨h1, h2, h3, h⟩
    · rintro (⟨h1, h2, h3, -⟩ | ⟨h1, h2, h⟩)
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, (isEdge_iff_isFaceOf_segment.1 h).1⟩
  have hdisj : Disjoint (nonEdgePairs X S) (edgePairs X S) :=
    Set.disjoint_left.2 fun p hp hq ↦ hp.2.2.2 hq.2.2
  have hA : (nonEdgePairs X S).Finite := hfin.subset (hunion ▸ Set.subset_union_left)
  have hB : (edgePairs X S).Finite := hfin.subset (hunion ▸ Set.subset_union_right)
  rw [← Set.ncard_union_eq hdisj hA hB, ← hunion]
  exact ncard_offDiag_add hS

/-- The edge pairs of `X` with both ends among the vertices of a face `C` of rank `3` are the
ordered edge pairs of the polygon `C`: `2 r` of them. -/
private theorem ncard_edgePairs_face (hX : PolytopeSet X) (C : Face X) (hC : C.rank = 3) :
    (edgePairs X (extremePoints ℝ (C : Set E))).ncard = 2 * (extremePoints ℝ (C : Set E)).ncard
      := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have h2 := Face.finrank_vectorSpan_eq_two_of_rank_eq_three hC
  have hset : edgePairs X (extremePoints ℝ (C : Set E)) =
      {p : E × E | IsEdge (C : Set E) p.1 p.2} := by
    ext p
    simp only [edgePairs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h⟩
      exact (isEdge_face_iff C h1.1 h2.1).2 h
    · intro h
      have h1 := h.symm.mem_extremePoints_right
      have h2 := h.mem_extremePoints_right
      exact ⟨h1, h2, (isEdge_face_iff C h1.1 h2.1).1 h⟩
  rw [hset, ncard_isEdge_pairs hCpoly, hCpoly.natCard_polygon_edges h2]

/-- **The number of diagonals of a `2`-face**: the ordered pairs of distinct vertices of a face `C`
of rank `3` that do not span an edge of `X` number `r (r - 1) - 2 r`, for `r = f_0(C)`. -/
private theorem ncard_nonEdgePairs_face (hX : PolytopeSet X) (C : Face X) (hC : C.rank = 3) :
    ((nonEdgePairs X (extremePoints ℝ (C : Set E))).ncard : ℤ) =
      ((extremePoints ℝ (C : Set E)).ncard : ℤ) * (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 1) -
        2 * ((extremePoints ℝ (C : Set E)).ncard : ℤ) := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have h := ncard_nonEdgePairs_add_ncard_edgePairs X hCpoly.extremePoints_finite
  rw [ncard_edgePairs_face hX C hC] at h
  have h' : (((nonEdgePairs X (extremePoints ℝ (C : Set E))).ncard : ℕ) : ℤ) +
      2 * ((extremePoints ℝ (C : Set E)).ncard : ℤ) +
      ((extremePoints ℝ (C : Set E)).ncard : ℤ) =
      ((extremePoints ℝ (C : Set E)).ncard : ℤ) * ((extremePoints ℝ (C : Set E)).ncard : ℤ) := by
    exact_mod_cast h
  linarith

/-- The diagonals of distinct faces of rank `3` are distinct pairs of vertices of `X`
(`Face.eq_of_not_isEdge`): the dependent pairs `(C, diagonal of C)` inject into the non-edge pairs
of vertices of `X`. -/
private theorem sum_ncard_nonEdgePairs_face_le (hX : PolytopeSet X) :
    ∑ᶠ C : {C : Face X // C.rank = 3}, ((nonEdgePairs X (extremePoints ℝ (C.val : Set E))).ncard :
        ℤ)
      ≤ ((nonEdgePairs X (extremePoints ℝ X)).ncard : ℤ) := by
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hV := hX.extremePoints_finite
  have hsub : ∀ C : Face X, extremePoints ℝ (C : Set E) ⊆ extremePoints ℝ X := fun C z hz ↦
    (C.isFaceOf.extremePoints_eq ▸ hz : z ∈ (C : Set E) ∩ extremePoints ℝ X).2
  let f : (Σ C : {C : Face X // C.rank = 3}, nonEdgePairs X (extremePoints ℝ (C.val : Set E))) →
      nonEdgePairs X (extremePoints ℝ X) := fun q ↦
    ⟨q.2.val, hsub _ q.2.property.1, hsub _ q.2.property.2.1, q.2.property.2.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨C, hC⟩, p, hp⟩ ⟨⟨C', hC'⟩, p', hp'⟩ h
    have hpp : p = p' := congrArg Subtype.val h
    subst hpp
    have : C = C' := Face.eq_of_not_isEdge hX hC hC' hp.1 hp.2.1 hp'.1 hp'.2.1 hp.2.2.1 hp.2.2.2
    subst this
    rfl
  have hfin : (nonEdgePairs X (extremePoints ℝ X)).Finite :=
    (hV.prod hV).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have := hfin.to_subtype
  have : ∀ C : {C : Face X // C.rank = 3},
      Finite (nonEdgePairs X (extremePoints ℝ (C.val : Set E))) := fun C ↦ by
    have finiteVertices := hV.subset (hsub C.val)
    have finitePairs : (nonEdgePairs X (extremePoints ℝ (C.val : Set E))).Finite :=
      (finiteVertices.prod finiteVertices).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    exact finitePairs.to_subtype
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sigma] at hcard
  simp only [Nat.card_coe_set_eq] at hcard
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hcard

/-! ### Clause (a) -/

/-- The excess `Δ₂(X)` of a polytope is nonnegative: a face of rank `3` has at least three
vertices (first sentence; no dimension hypothesis). -/
theorem twoFaceExcess_nonneg (hX : PolytopeSet X) : 0 ≤ twoFaceExcess X := by
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  rw [twoFaceExcess, finsum_eq_sum_of_fintype]
  refine Finset.sum_nonneg fun C _ ↦ ?_
  have := three_le_ncard_extremePoints_twoFace hX C.val C.property
  omega

/-- For every polytope `X`, in every dimension,
`4 Δ₂(X) + 2 f_1(X) ≤ f_0(X) (f_0(X) - 1)`, that is `2 Δ₂ + f_1 ≤ C(f_0, 2)`. -/
theorem four_mul_twoFaceExcess_add_le (hX : PolytopeSet X) :
    4 * twoFaceExcess X + 2 * (Nat.card {G : Face X // G.rank = 2} : ℤ) ≤
      ((extremePoints ℝ X).ncard : ℤ) * (((extremePoints ℝ X).ncard : ℤ) - 1) := by
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hsum := sum_ncard_nonEdgePairs_face_le hX
  have hall := ncard_nonEdgePairs_add_ncard_edgePairs X hX.extremePoints_finite
  have hedge : edgePairs X (extremePoints ℝ X) = {p : E × E | IsEdge X p.1 p.2} := by
    ext p
    exact ⟨fun h ↦ h.2.2, fun h ↦
      ⟨h.symm.mem_extremePoints_right, h.mem_extremePoints_right, h⟩⟩
  rw [hedge, ncard_isEdge_pairs hX] at hall
  have hall' : (((nonEdgePairs X (extremePoints ℝ X)).ncard : ℕ) : ℤ) +
      2 * (Nat.card {G : Face X // G.rank = 2} : ℤ) + ((extremePoints ℝ X).ncard : ℤ) =
      ((extremePoints ℝ X).ncard : ℤ) * ((extremePoints ℝ X).ncard : ℤ) := by
    exact_mod_cast hall
  have hterm : ∀ C : {C : Face X // C.rank = 3},
      4 * (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) ≤
        ((nonEdgePairs X (extremePoints ℝ (C.val : Set E))).ncard : ℤ) := fun C ↦ by
    rw [ncard_nonEdgePairs_face hX C.val C.property]
    have : 3 ≤ (extremePoints ℝ (C.val : Set E)).ncard :=
      three_le_ncard_extremePoints_twoFace hX C.val C.property
    have h3 : (3 : ℤ) ≤ ((extremePoints ℝ (C.val : Set E)).ncard : ℤ) := by exact_mod_cast this
    generalize ((extremePoints ℝ (C.val : Set E)).ncard : ℤ) = r at h3 ⊢
    rcases eq_or_lt_of_le h3 with rfl | h4
    · norm_num
    · nlinarith
  rw [twoFaceExcess, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [finsum_eq_sum_of_fintype] at hsum
  have := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ) ↦ hterm C
  linarith

/-! ### Clauses (b) and (d) -/

/-- For a four-polytope, `4 g ≤ 2 u + v² - 3 v`, with `g = toricG2 X`,
`u = charge X` and `v = vertexSurplus X`. -/
theorem four_mul_toricG2_le_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    4 * toricG2 X ≤ 2 * charge X + vertexSurplus X ^ 2 - 3 * vertexSurplus X := by
  have h := four_mul_twoFaceExcess_add_le hX
  rw [toricG2_eq_twoFaceExcess, h4]
  simp only [charge, vertexSurplus, Nat.cast_ofNat]
  norm_num [Nat.choose]
  nlinarith

/-- For a four-polytope, `2 g ≤ v (v + 1)`, with `g = toricG2 X` and
`v = vertexSurplus X`. -/
theorem two_mul_toricG2_le_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    2 * toricG2 X ≤ vertexSurplus X * (vertexSurplus X + 1) := by
  have h := four_mul_twoFaceExcess_add_le hX
  have h0 := twoFaceExcess_nonneg hX
  rw [toricG2_eq_twoFaceExcess, h4]
  simp only [vertexSurplus, Nat.cast_ofNat]
  norm_num [Nat.choose]
  nlinarith

end PolytopeSet

end KalaiD5
