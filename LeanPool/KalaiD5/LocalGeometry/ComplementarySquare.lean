/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.ComplementaryRestriction
public import LeanPool.KalaiD5.Geometry.PolygonEdges

/-!
# The square of a six-vertex ridge

Write `V(F)` for `extremePoints ℝ F`.

* (b) `PolytopeSet.exists_square_of_natCard_twoFaces_eq_seven`: a three-polytope `K` with six
  vertices and seven `2`-faces has a `2`-face with four vertices. The excess
  `Δ₂(K) = ∑_C (f₀(C) - 3)` over the `2`-faces is `2 (f₀ - 4) - (f₂ - 4) = 1`
  (`twoFaceExcess_eq_of_finrank_eq_three`) and every summand is nonnegative
  (`three_le_ncard_extremePoints_twoFace`), so some summand is `1` (this is the existence clause
  of "exactly one square, every other `2`-face a triangle", the only clause used).
* (d) `PolytopeSet.card_le_two_of_complementary_of_square`: let `X` be a four-polytope with eight
  vertices, `M` a family of pairs of tetrahedral facets with disjoint vertex sets, no facet an
  entry of two different pairs, `R` a facet with six vertices and `Q` a facet of `R` with four
  vertices. Then `|M| ≤ 2`. Restricting a pair to `R` (`exists_complementary_restriction`,
  `d = 4`) and then to `Q` (`d = 3`) gives a pair of complementary edges of `Q`. The map is
  injective by `sym2_eq_of_complementary_of_inter_eq` at both levels with the hypothesis on `M`.
  A quadrilateral has four edges (`natCard_rank_two_of_finrank_eq_two`) and an edge lies in at most
  one complementary pair, so there are at most two pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Part (b): a six-vertex three-polytope with seven two-faces has a
square. -/
theorem PolytopeSet.exists_square_of_natCard_twoFaces_eq_seven {K : Set E}
    (hK : PolytopeSet K) (h3 : finrank ℝ (vectorSpan ℝ K) = 3)
    (h6 : (extremePoints ℝ K).ncard = 6) (h7 : Nat.card {C : Face K // C.rank = 3} = 7) :
    ∃ Q : Face K, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 := by
  classical
  have hex := hK.twoFaceExcess_eq_of_finrank_eq_three h3
  rw [h6, h7] at hex
  have := hK.finite_face
  have := Fintype.ofFinite {C : Face K // C.rank = 3}
  rw [twoFaceExcess, finsum_eq_sum_of_fintype] at hex
  have hnn : ∀ C ∈ (Finset.univ : Finset {C : Face K // C.rank = 3}),
      0 ≤ (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) := fun C _ ↦ by
    have := three_le_ncard_extremePoints_twoFace hK C.val C.property
    omega
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun C : {C : Face K // C.rank = 3} ↦ (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3))
    (by rw [hex]; norm_num)
  have hle := Finset.single_le_sum hnn (Finset.mem_univ C)
  rw [hex] at hle
  have h0 := hnn C (Finset.mem_univ C)
  exact ⟨C.val, C.property, by omega⟩

/-! ### Part (d) -/

namespace PolytopeSet

/-- The vertices of a face of `P` are vertices of `P`. -/
private theorem extremePoints_face_subset {P : Set E} (G : Face P) :
    extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ P := fun _ hx ↦
  ((Set.ext_iff.1 G.isFaceOf.extremePoints_eq _).1 hx).2

/-- In a polygon with four vertices, two edges `U₁`, `U₂` of the same vertex set have the same
complementary edge: it has the remaining two vertices, and a face is determined by its vertices. -/
private theorem eq_of_complementary_of_eq {P : Set E} (hP : PolytopeSet P)
    (h4 : (extremePoints ℝ P).ncard = 4) {U₁ U₁' U₂ U₂' : Face P}
    (h₁ : (extremePoints ℝ (U₁ : Set E)).ncard = 2) (h₁' : (extremePoints ℝ (U₁' : Set E)).ncard
      = 2)
    (h₂ : (extremePoints ℝ (U₂ : Set E)).ncard = 2) (h₂' : (extremePoints ℝ (U₂' : Set E)).ncard
      = 2)
    (hd₁ : Disjoint (extremePoints ℝ (U₁ : Set E)) (extremePoints ℝ (U₁' : Set E)))
    (hd₂ : Disjoint (extremePoints ℝ (U₂ : Set E)) (extremePoints ℝ (U₂' : Set E)))
    (h : U₁ = U₂) : U₁' = U₂' := by
  have hfin := hP.extremePoints_finite
  have hu : ∀ {A B : Face P}, (extremePoints ℝ (A : Set E)).ncard = 2 →
      (extremePoints ℝ (B : Set E)).ncard = 2 →
      Disjoint (extremePoints ℝ (A : Set E)) (extremePoints ℝ (B : Set E)) →
      extremePoints ℝ (A : Set E) ∪ extremePoints ℝ (B : Set E) = extremePoints ℝ P :=
    fun {A B} hA hB hd ↦ eq_of_subset_of_ncard_le
      (union_subset (extremePoints_face_subset A) (extremePoints_face_subset B))
      (by rw [ncard_union_eq hd (hfin.subset (extremePoints_face_subset A))
        (hfin.subset (extremePoints_face_subset B)), hA, hB, h4]) hfin
  have u₁ := hu h₁ h₁' hd₁
  have u₂ := hu h₂ h₂' hd₂
  subst h
  refine SetLike.coe_injective ((U₁'.isFaceOf.polytopeSet hP).eq_of_extremePoints_eq
    (U₂'.isFaceOf.polytopeSet hP) ?_)
  ext x
  constructor
  · intro hx
    have hxP : x ∈ extremePoints ℝ P := extremePoints_face_subset _ hx
    rw [← u₂] at hxP
    exact hxP.resolve_left fun hx₁ ↦ Set.disjoint_left.1 hd₁ hx₁ hx
  · intro hx
    have hxP : x ∈ extremePoints ℝ P := extremePoints_face_subset _ hx
    rw [← u₁] at hxP
    exact hxP.resolve_left fun hx₁ ↦ Set.disjoint_left.1 hd₂ hx₁ hx

/-- A complementary pair `(S, S')` of tetrahedral facets of an eight-vertex four-polytope `X`
restricts to a complementary pair of triangles `T = S ∩ R`, `T' = S' ∩ R` of a six-vertex facet `R`
(the complementary restriction lemma (a), `d = 4`), and then to a complementary pair of edges
`U = T ∩ Q`, `U' = T' ∩ Q` of a four-vertex facet `Q` of `R` (`d = 3`). -/
private theorem exists_restriction_to_square {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    {R : Face X} (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    {Q : Face (R : Set E)} (hQ : Q.rank = 3) (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4)
    {S S' : Face X} (hS : S.rank = 4) (hSn : (extremePoints ℝ (S : Set E)).ncard = 4)
    (hS' : S'.rank = 4) (hS'n : (extremePoints ℝ (S' : Set E)).ncard = 4)
    (hd : Disjoint (extremePoints ℝ (S : Set E)) (extremePoints ℝ (S' : Set E))) :
    ∃ T T' : Face (R : Set E), ∃ U U' : Face (Q : Set E),
      (T : Set E) = (S : Set E) ∩ R ∧ (T' : Set E) = (S' : Set E) ∩ R ∧
      (T.rank = 3 ∧ (extremePoints ℝ (T : Set E)).ncard = 3) ∧
      (T'.rank = 3 ∧ (extremePoints ℝ (T' : Set E)).ncard = 3) ∧
      Disjoint (extremePoints ℝ (T : Set E)) (extremePoints ℝ (T' : Set E)) ∧
      (U : Set E) = (T : Set E) ∩ Q ∧ (U' : Set E) = (T' : Set E) ∩ Q ∧
      (U.rank = 2 ∧ (extremePoints ℝ (U : Set E)).ncard = 2) ∧
      (U'.rank = 2 ∧ (extremePoints ℝ (U' : Set E)).ncard = 2) ∧
      Disjoint (extremePoints ℝ (U : Set E)) (extremePoints ℝ (U' : Set E)) := by
  obtain ⟨-, -, T, T', hT, hT', hTr, hT'r, hTn, hT'n, hTd⟩ :=
    hX.exists_complementary_restriction (d := 4) (by norm_num) h4 (by omega) hR (by omega)
      hS hSn hS' hS'n hd
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  obtain ⟨-, -, U, U', hU, hU', hUr, hU'r, hUn, hU'n, hUd⟩ :=
    hRp.exists_complementary_restriction (d := 3) (by norm_num) hR3 (by omega) hQ (by omega)
      (S := T) (S' := T') (by omega) (by omega) (by omega) (by omega) hTd
  exact ⟨T, T', U, U', hT, hT', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hTd, hU, hU',
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hUd⟩

/-- Part (d): a square in a six-vertex facet bounds the complementary
tetrahedral pairs by two. -/
theorem card_le_two_of_complementary_of_square {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard = 8)
    (M : Finset (Face X × Face X))
    (hM : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧
      (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)))
    (hMM : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    {R : Face X} (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    {Q : Face (R : Set E)} (hQ : Q.rank = 3) (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) :
    M.card ≤ 2 := by
  classical
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hRp
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  have hQ2 : finrank ℝ (vectorSpan ℝ (Q : Set E)) = 2 :=
    Q.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hQ
  -- the restrictions of each pair of `M` to `R`, and then to `Q`
  have hdat : ∀ p : M, ∃ T T' : Face (R : Set E), ∃ U U' : Face (Q : Set E),
      (T : Set E) = (p.val.1 : Set E) ∩ R ∧ (T' : Set E) = (p.val.2 : Set E) ∩ R ∧
      (T.rank = 3 ∧ (extremePoints ℝ (T : Set E)).ncard = 3) ∧
      (T'.rank = 3 ∧ (extremePoints ℝ (T' : Set E)).ncard = 3) ∧
      Disjoint (extremePoints ℝ (T : Set E)) (extremePoints ℝ (T' : Set E)) ∧
      (U : Set E) = (T : Set E) ∩ Q ∧ (U' : Set E) = (T' : Set E) ∩ Q ∧
      (U.rank = 2 ∧ (extremePoints ℝ (U : Set E)).ncard = 2) ∧
      (U'.rank = 2 ∧ (extremePoints ℝ (U' : Set E)).ncard = 2) ∧
      Disjoint (extremePoints ℝ (U : Set E)) (extremePoints ℝ (U' : Set E)) := fun p ↦ by
    obtain ⟨h1, h2, h3, h4', h5⟩ := hM p.val p.property
    exact exists_restriction_to_square hX h4 h8 hR hR6 hQ hQ4 h1 h3 h2 h4' h5
  choose T T' U U' hT hT' hTd hT'd hTdisj hU hU' hUd hU'd hUdisj using hdat
  -- the map `p ↦ (U p, U' p)` is injective, up to exchanging the two entries
  have hinj : ∀ p q : M, ((U p = U q ∧ U' p = U' q) ∨ (U p = U' q ∧ U' p = U q)) → p = q := by
    intro p q hpq
    have e2 : s((T p : Set E) ∩ Q, (T' p : Set E) ∩ Q) = s((T q : Set E) ∩ Q, (T' q : Set E) ∩
      Q) := by
      rw [← hU p, ← hU' p, ← hU q, ← hU' q]
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have e2' := hRp.sym2_eq_of_complementary_of_inter_eq (d := 3) (by norm_num) hR3 (by omega)
      (R := Q) hQ (by omega) (hTd p) (hT'd p) (hTd q) (hT'd q) (hTdisj p) (hTdisj q) e2
    have e1 := congrArg (Sym2.map fun F : Face (R : Set E) ↦ (F : Set E)) e2'
    simp only [Sym2.map_mk] at e1
    rw [hT p, hT' p, hT q, hT' q] at e1
    obtain ⟨hp1, hp2, hp1n, hp2n, hpd⟩ := hM p.val p.property
    obtain ⟨hq1, hq2, hq1n, hq2n, hqd⟩ := hM q.val q.property
    have e0 := hX.sym2_eq_of_complementary_of_inter_eq (d := 4) (by norm_num) h4 (by omega) hR
      (by omega) ⟨hp1, hp1n⟩ ⟨hp2, hp2n⟩ ⟨hq1, hq1n⟩ ⟨hq2, hq2n⟩ hpd hqd e1
    by_contra hne
    have hne' : p.val ≠ q.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨-, h12, -, -⟩ := hMM p.val p.property q.val q.property hne'
    rcases Sym2.eq_iff.1 e0 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact hne' (Prod.ext h1 h2)
    · exact h12 h1
  -- the pairs of edges `{U p, U' p}` are pairwise disjoint
  have hcomp : ∀ {A A' B B' : Face (Q : Set E)}, (extremePoints ℝ (A : Set E)).ncard = 2 →
      (extremePoints ℝ (A' : Set E)).ncard = 2 → (extremePoints ℝ (B : Set E)).ncard = 2 →
      (extremePoints ℝ (B' : Set E)).ncard = 2 →
      Disjoint (extremePoints ℝ (A : Set E)) (extremePoints ℝ (A' : Set E)) →
      Disjoint (extremePoints ℝ (B : Set E)) (extremePoints ℝ (B' : Set E)) → A = B → A' = B' :=
    fun hA hA' hB hB' hdA hdB ↦ eq_of_complementary_of_eq hQp hQ4 hA hA' hB hB' hdA hdB
  have hdisj : ∀ p q : M, p ≠ q → Disjoint ({U p, U' p} : Finset (Face (Q : Set E)))
      {U q, U' q} := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    apply hpq
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hinj p q (Or.inl ⟨h, hcomp (hUd p).2 (hU'd p).2 (hUd q).2 (hU'd q).2 (hUdisj p)
        (hUdisj q) h⟩)
    · exact hinj p q (Or.inr ⟨h, hcomp (hUd p).2 (hU'd p).2 (hU'd q).2 (hUd q).2 (hUdisj p)
        (hUdisj q).symm h⟩)
    · exact hinj p q (Or.inr ⟨(hcomp (hU'd p).2 (hUd p).2 (hUd q).2 (hU'd q).2 (hUdisj p).symm
        (hUdisj q) h), h⟩)
    · exact hinj p q (Or.inl ⟨(hcomp (hU'd p).2 (hUd p).2 (hU'd q).2 (hUd q).2 (hUdisj p).symm
        (hUdisj q).symm h), h⟩)
  -- each pair has two distinct edges of `Q`, and `Q` has four edges
  have := hQp.finite_face
  have := Fintype.ofFinite (Face (Q : Set E))
  have hne : ∀ p : M, U p ≠ U' p := fun p h ↦ by
    have hd := hUdisj p
    rw [← h, disjoint_self] at hd
    have h2 := (hUd p).2
    rw [hd, Set.bot_eq_empty, ncard_empty] at h2
    omega
  have hN : (Finset.univ.filter fun D : Face (Q : Set E) ↦ D.rank = 2).card = 4 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (hQp.natCard_polygon_edges hQ2).trans hQ4
  have hsub : (Finset.univ : Finset M).biUnion (fun p ↦ ({U p, U' p} : Finset (Face (Q : Set E)))) ⊆
      Finset.univ.filter fun D : Face (Q : Set E) ↦ D.rank = 2 := by
    intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl
    · exact ⟨Finset.mem_univ _, (hUd p).1⟩
    · exact ⟨Finset.mem_univ _, (hU'd p).1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion fun p _ q _ hpq ↦ hdisj p q hpq, hN] at hcard
  simp only [Finset.card_pair (hne _), Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul] at hcard
  omega

end PolytopeSet

end KalaiD5
