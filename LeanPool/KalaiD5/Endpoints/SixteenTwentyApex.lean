/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SixteenTwentyBases

/-!
# A vertex that is the apex of all its facets on the saturated `(16, 20)` shore

Clauses (c) and (f) of sixteen twenty bases are proved here as private helpers.

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with twenty
facets, `τ(X) ≤ 2`, and
* (P1) `hN`: every facet `N` has seven vertices, is a pyramid, and has charge `u_N ∈ {1, 2}`;
* (P2) `hH`: at most two antipodal pairs of facets have charge `u ≥ 2`.

A *base* is a ridge (a face of rank `4`) with six vertices, a *square* a `2`-face (a face of rank
`3`) with four vertices. `CentralAt.exists_vertex_degreeExcess_eq_two_of_sevenPyramids` gives a
vertex `v` of `X` that is the apex of every facet `N ∋ v`, so `α^N_v = 6 - 4 = 2`.

* Some facet `N₀` has `u = 1`: otherwise all ten antipodal pairs of facets have charge `2`.
  Its base `B` has `4 - 1 = 3` squares (`IsPyramid.natCard_squares_base_of_seven`, clause (c)),
  any two of which share a point, since `4 + 4 > 6`. Let `v` be the apex of `N₀`.
* Each square `S_i ≤ B` lies in a second base `B_i` (sixteen twenty bases (d)). The bases
  `B, B_1, B_2, B_3` are distinct (clause (f)) and pairwise meet, so with their negatives they
  are eight distinct bases (`B' ∩ -B' = ∅` for a proper face, rig in cs).
* Call a base *good* if some facet is the pyramid over it with apex `v` or `-v`. Good bases are
  closed under negation and under crossing a square (sixteen twenty bases (e)); so are the
  other bases. The eight bases above are good. A base `B*` that is not good has a square `S`
  (clause (c)), and `B*`, its neighbour across `S`, and their negatives are four bases that are
  not good. As there are ten bases (sixteen twenty bases (b)), every base is good.
* No base contains `v`: the apex of a pyramid is not in its base, and a facet does not contain two
  antipodal points. So `v` is the apex of every facet `N ∋ v` (`IsPyramid.extremePoints_eq`), and
  lies in `f₀(B_N) = 6` edges of `N` (`IsPyramid.natCard_edges_apex`).

Counting is `Finset.card` on the finite type of faces. No hypothesis supplies a base, an apex, an
incidence, or a count of the objects counted here.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers: negation -/

/-- The negative of a pyramid is the pyramid over the negative base with the negative apex. -/
private theorem isPyramid_neg {Y R : Set E} {a : E} (h : IsPyramid Y R a) :
    IsPyramid (-Y) (-R) (-a) where
  polytopeSet := h.polytopeSet.neg
  notMem_affineSpan := by
    intro hmem
    let f : E →ᵃ[ℝ] E := (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toLinearMap.toAffineMap
    have hR : -R = f '' R := by
      rw [← Set.image_neg_eq_neg]
      rfl
    rw [hR, ← AffineSubspace.map_span] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have hba' : b = a := by
      have : -b = -a := hba
      exact neg_injective this
    exact h.notMem_affineSpan (hba' ▸ hb)
  eq_convexHull := by rw [h.eq_convexHull, ← convexHull_neg, Set.neg_insert]

/-- The negative of a face of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (F : Face X) : Face X :=
  ⟨-(F : Set E), hc.isFaceOf_neg F.isFaceOf⟩

private theorem negFace_negFace (hc : CentralAt 0 X) (F : Face X) :
    negFace hc (negFace hc F) = F :=
  SetLike.coe_injective (neg_neg (F : Set E))

private theorem rank_negFace (hc : CentralAt 0 X) (F : Face X) : (negFace hc F).rank = F.rank :=
  Face.rank_eq_of_coe_eq_neg rfl

private theorem ncard_negFace (hc : CentralAt 0 X) (F : Face X) :
    (extremePoints ℝ (negFace hc F : Set E)).ncard = (extremePoints ℝ (F : Set E)).ncard := by
  change (extremePoints ℝ (-(F : Set E))).ncard = _
  rw [extremePoints_neg, Set.ncard_neg]

/-- **Pairs of antipodes**: if the faces in `A` are proper and pairwise meet, then `A` and `-A` are
disjoint, so a set `U ⊇ A` closed under negation has at least `2 |A|` elements. -/
private theorem two_mul_card_le (hc : CentralAt 0 X) {A U : Finset (Face X)} (hAU : A ⊆ U)
    (hU : ∀ F ∈ U, negFace hc F ∈ U) (hA : ∀ F ∈ A, (F : Set E) ≠ X)
    (hint : ∀ F ∈ A, ∀ G ∈ A, ((F : Set E) ∩ G).Nonempty) : 2 * A.card ≤ U.card := by
  classical
  have hdisj : Disjoint A (A.image (negFace hc)) := by
    rw [Finset.disjoint_left]
    intro F hF hF'
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF'
    obtain ⟨x, hx1, hx2⟩ := hint _ hF G hG
    have h0 := hc.inter_neg_eq_empty G.isFaceOf (hA G hG)
    exact (h0 ▸ (⟨hx2, hx1⟩ : x ∈ (G : Set E) ∩ -(G : Set E)) : x ∈ (∅ : Set E))
  have hinj : Set.InjOn (negFace hc) A := fun F _ G _ h ↦ by
    simpa [negFace_negFace] using congrArg (negFace hc) h
  calc 2 * A.card = (A ∪ A.image (negFace hc)).card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
        ring
    _ ≤ U.card := Finset.card_le_card (Finset.union_subset hAU fun F hF ↦ by
        obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
        exact hU G (hAU hG))

/-! ### Private helpers: faces, squares and bases -/

/-- A full-dimensional set in a five-dimensional space spans five dimensions. -/
private theorem finrank_vectorSpan_eq_five (hfull : FullDim X) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- A face of rank `5` of a five-dimensional `X` is a proper face. -/
private theorem coe_ne_of_rank_eq_five (hfull : FullDim X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) : (F : Set E) ≠ X :=
  F.coe_ne_of_rank_eq_finrank (by rw [hF, finrank_vectorSpan_eq_five hfull h5])
    (by rw [finrank_vectorSpan_eq_five hfull h5]; norm_num)

/-- A face of rank `4` of a five-dimensional `X` is a proper face. -/
private theorem coe_ne_of_rank_eq_four (hX : PolytopeSet X) (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 4) : (F : Set E) ≠ X := by
  intro h
  have := (Face.coe_eq_iff_rank_eq hX hfull.nonempty F).1 h
  rw [finrank_vectorSpan_eq_five hfull h5] at this
  omega

/-- Some facet has charge `1` (proof of sixteen twenty apex): otherwise all ten antipodal
pairs of facets have charge `2`, against (P2). -/
private theorem exists_facet_charge_eq_one
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : fv X 5 = 20)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) :
    ∃ N : Face X, N.rank = 5 ∧ charge (N : Set E) = 1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hall : ∀ π : AntipodalPairs X 5, 2 ≤ pairCharge π := fun π ↦ by
    induction π using Quotient.ind with
    | _ G =>
      change 2 ≤ charge ((G.val : Face X) : Set E)
      rcases (hN G.val G.property).2.2 with h | h
      · exact absurd h (hno G.val G.property)
      · omega
  have h1 : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} =
      Nat.card (AntipodalPairs X 5) := Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  have h2 := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by norm_num)
    (by rw [finrank_vectorSpan_eq_five hfull h5])
  have h3 : Nat.card {N : Face X // N.rank = 5} = 20 := by exact_mod_cast hm
  omega

/-- **Sixteen twenty bases (c)**, the count: if a facet `N` is the pyramid over a base `B`,
then `B` has `4 - u_N` squares (`IsPyramid.natCard_squares_base_of_seven`, with (a)). -/
private theorem natCard_squares_add_charge [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {N B : Face X} (hN5 : N.rank = 5) {a : E} (ha : IsPyramid (N : Set E) (B : Set E) a) :
    (Nat.card {S : Face X // S ≤ B ∧ S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4} : ℤ) +
      charge (N : Set E) = 4 := by
  have h := ha.natCard_squares_base_of_seven (N.finrank_vectorSpan_of_rank_eq_add_one hN5)
    (hN N hN5).1 fun C hC ↦ hc.ncard_twoFace_ne_five_of_sevenPyramids hX hfull h5 hN hH
      (C := ⟨C, C.isFaceOf.trans N.isFaceOf⟩) ((Face.rank_eq_of_coe_eq rfl).trans hC)
  rw [← h, Nat.card_congr
    { toFun := fun C ↦ ⟨⟨C.val, C.val.isFaceOf.trans B.isFaceOf⟩, C.val.isFaceOf.isExtreme.subset,
        (Face.rank_eq_of_coe_eq rfl).trans C.property.1, C.property.2⟩
      invFun := fun S ↦ ⟨⟨S.val, S.val.isFaceOf.of_subset B.isFaceOf S.property.1⟩,
        (Face.rank_eq_of_coe_eq rfl).trans S.property.2.1, S.property.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl :
      {C : Face (B : Set E) // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} ≃
        {S : Face X // S ≤ B ∧ S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4}}]

/-- **Sixteen twenty bases (c)**, two squares share a point: two squares in a base `B` meet,
as `4 + 4 > 6 = f₀(B)`. -/
private theorem inter_nonempty_of_squares (hX : PolytopeSet X) {B S S' : Face X}
    (hB6 : (extremePoints ℝ (B : Set E)).ncard = 6)
    (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4)
    (hS'4 : (extremePoints ℝ (S' : Set E)).ncard = 4) (hSB : S ≤ B) (hS'B : S' ≤ B) :
    ((S : Set E) ∩ S').Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hsub : ∀ {K : Face X}, K ≤ B → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (B : Set E) :=
    fun {K} hKB ↦
      (K.isFaceOf.of_subset B.isFaceOf hKB).isExtreme.extremePoints_subset_extremePoints
  have hdisj : Disjoint (extremePoints ℝ (S : Set E)) (extremePoints ℝ (S' : Set E)) :=
    Set.disjoint_left.2 fun x hx hx' ↦
      (h ▸ (⟨extremePoints_subset hx, extremePoints_subset hx'⟩ : x ∈ (S : Set E) ∩ S') :
        x ∈ (∅ : Set E))
  have hfin := (B.isFaceOf.polytopeSet hX).extremePoints_finite
  have hle := Set.ncard_le_ncard (Set.union_subset (hsub hSB) (hsub hS'B)) hfin
  rw [Set.ncard_union_eq hdisj ((hfin.subset (hsub hSB))) (hfin.subset (hsub hS'B))] at hle
  omega

/-- **Sixteen twenty bases (f)**, first part: two distinct ridges `B ≠ B'` share at most one
`2`-face. Their intersection is a face `F < B`, of rank at most `3`, so a `2`-face `S ≤ F` equals
`F` (cnt in faces (b)). -/
private theorem eq_of_le_of_le (hX : PolytopeSet X) {B B' S S' : Face X} (hB : B.rank = 4)
    (hB' : B'.rank = 4) (hBB' : B' ≠ B) (hS : S.rank = 3) (hS' : S'.rank = 3) (hSB : S ≤ B)
    (hSB' : S ≤ B') (hS'B : S' ≤ B) (hS'B' : S' ≤ B') : S = S' := by
  have hmono := Face.rank_strictMono hX
  let F : Face X := ⟨(B : Set E) ∩ B', B.isFaceOf.inter B'.isFaceOf⟩
  have hFB : F ≤ B := inter_subset_left
  have hFne : F ≠ B := by
    intro h
    have hle : B ≤ B' := fun x hx ↦ by
      rw [← h] at hx
      exact hx.2
    rcases hle.lt_or_eq with hlt | heq
    · have := hmono hlt
      omega
    · exact hBB' heq.symm
  have hF : F.rank < 4 := hB ▸ hmono (lt_of_le_of_ne hFB hFne)
  have key : ∀ {K : Face X}, K.rank = 3 → K ≤ B → K ≤ B' → K = F := fun {K} hK hKB hKB' ↦ by
    rcases (show K ≤ F from subset_inter hKB hKB').lt_or_eq with hlt | heq
    · have := hmono hlt
      omega
    · exact heq
  exact (key hS hSB hSB').trans (key hS' hS'B hS'B').symm

/-- **Sixteen twenty bases (d)**, the base across a square: a square `S` in a base `B` lies in
a second base `B' ≠ B`. -/
private theorem exists_base_ne_of_square [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hτ : toricTau X ≤ 2)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {B S : Face X} (hB : B.rank = 4) (hB6 : (extremePoints ℝ (B : Set E)).ncard = 6)
    (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4) (hSB : S ≤ B) :
    ∃ B' : Face X, B'.rank = 4 ∧ (extremePoints ℝ (B' : Set E)).ncard = 6 ∧ S ≤ B' ∧ B' ≠ B := by
  obtain ⟨y, hy, -⟩ := (Nat.card_eq_two_iff' (⟨B, hSB, hB, hB6⟩ :
    {B : Face X // S ≤ B ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6})).1
    (hc.natCard_bases_ge_square_of_sevenPyramids hX hfull h5 hτ hN hH hS hS4)
  exact ⟨y.val, y.property.2.1, y.property.2.2, y.property.1, fun h ↦ hy (Subtype.ext h)⟩

/-- **Sixteen twenty bases (c)**, a square in every base: a base `B` lies in a facet `N`
(ridge neighbours), is the base of `N` (sixteen twenty bases (b)), and so has
`4 - u_N ≥ 2` squares. -/
private theorem exists_square_of_base [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {B : Face X} (hB : B.rank = 4) (hB6 : (extremePoints ℝ (B : Set E)).ncard = 6) :
    ∃ S : Face X, S ≤ B ∧ S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4 := by
  have h2 := hX.natCard_facets_ge_ridge (k := 3)
    (by rw [finrank_vectorSpan_eq_five hfull h5]) B hB
  have hpos : 0 < Nat.card {F : Face X // B ≤ F ∧ F.rank = 3 + 2} := by omega
  obtain ⟨⟨N, hBN, hN5⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  obtain ⟨B', -, -, -, ⟨a, ha⟩, huniq⟩ := hc.exists_base_of_sevenPyramids hX hfull h5 hN hH hN5
  obtain rfl := huniq B hBN hB hB6
  have hsq := natCard_squares_add_charge hX hfull hc h5 hN hH hN5 ha
  have hpos : 0 < Nat.card
      {S : Face X // S ≤ B ∧ S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4} := by
    rcases (hN N hN5).2.2 with h | h <;> omega
  obtain ⟨⟨S, hS⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨S, hS⟩

/-- Three distinct elements of a type with three elements. -/
private theorem exists_three_of_natCard_eq_three {α : Type*} (h : Nat.card α = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := Finset.card_eq_three.1 h
  exact ⟨a, b, c, hab, hac, hbc⟩

/-! ### Sixteen twenty apex -/

/-- **Sixteen twenty apex**: under (P1), (P2), `τ(X) ≤ 2` and twenty facets, `X` has a
vertex `v` that is the apex of every facet `N ∋ v`, so that `v` lies in exactly `f₀(B_N) = 6` edges
of `N`: `α^N_v = 2`. The apex `v` of a facet with `u = 1` works. Its base `B` has three squares; the
bases `±B` and `±B_i` across them are eight distinct bases over which some facet has apex `±v`.
The bases with this property and the others are both closed under negation and under crossing a
square (sixteen twenty bases (e)); a base of the second kind would give four of them, and
there are only ten bases. So no base contains `v`, and `v` is the apex of each facet through it. -/
theorem CentralAt.exists_vertex_degreeExcess_eq_two_of_sevenPyramids [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (hm : fv X 5 = 20) (hτ : toricTau X ≤ 2)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) :
    ∃ v ∈ extremePoints ℝ X, ∀ F : Face X, F.rank = 5 → v ∈ (F : Set E) →
      degreeExcess (F : Set E) v = 2 := by
  classical
  have := hX.finite_face
  have : Fintype (Face X) := Fintype.ofFinite _
  -- a facet `N₀` with `u = 1`, its base `B` and its apex `v`
  obtain ⟨N₀, hN₀5, hu⟩ := exists_facet_charge_eq_one hX hfull hc h5 hm hN hH
  obtain ⟨B, hBN₀, hB4, hB6, ⟨v, hv⟩, -⟩ :=
    hc.exists_base_of_sevenPyramids hX hfull h5 hN hH hN₀5
  -- a base is *good* if some facet is the pyramid over it with apex `v` or `-v`
  let good : Face X → Prop := fun B' ↦ ∃ (N : Face X) (w : E), (w = v ∨ w = -v) ∧
    N.rank = 5 ∧ B' ≤ N ∧ IsPyramid (N : Set E) (B' : Set E) w
  have hgB : good B := ⟨N₀, v, Or.inl rfl, hN₀5, hBN₀, hv⟩
  have hneg : ∀ {B'}, good B' → good (negFace hc B') := by
    rintro B' ⟨N, w, hw, hN5, hB'N, hpyr⟩
    refine ⟨negFace hc N, -w, ?_, (rank_negFace hc N).trans hN5, Set.neg_subset_neg.2 hB'N,
      isPyramid_neg hpyr⟩
    rcases hw with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg v)
  -- crossing a square keeps a base good (sixteen twenty bases (e))
  have hcross : ∀ {B' B'' S : Face X}, B'.rank = 4 →
      (extremePoints ℝ (B' : Set E)).ncard = 6 → B''.rank = 4 →
      (extremePoints ℝ (B'' : Set E)).ncard = 6 → B'' ≠ B' → S.rank = 3 →
      (extremePoints ℝ (S : Set E)).ncard = 4 → S ≤ B' → S ≤ B'' → good B' → good B'' := by
    rintro B' B'' S hB' hB'6 hB'' hB''6 hne hS hS4 hSB' hSB'' ⟨N, w, hw, hN5, hB'N, hpyr⟩
    obtain ⟨N', hN'5, hB''N', hpyr'⟩ := hc.exists_apex_opposite_of_sevenPyramids hX hfull h5
      hτ hN hH hN5 hB'N hB' hB'6 hB'' hB''6 hne hS hS4 hSB' hSB'' hpyr
    exact ⟨N', w, hw, hN'5, hB''N', hpyr'⟩
  -- the ten bases
  let bases : Finset (Face X) := Finset.univ.filter fun B' ↦
    B'.rank = 4 ∧ (extremePoints ℝ (B' : Set E)).ncard = 6
  have hmem : ∀ {B'}, B' ∈ bases ↔ B'.rank = 4 ∧ (extremePoints ℝ (B' : Set E)).ncard = 6 := by
    simp [bases]
  have hbases : bases.card = 10 := by
    rw [← hc.natCard_bases_of_sevenPyramids hX hfull h5 hm hN hH, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hnegb : ∀ B' ∈ bases, negFace hc B' ∈ bases := fun B' h ↦ by
    rw [hmem] at h ⊢
    exact ⟨(rank_negFace hc B').trans h.1, (ncard_negFace hc B').trans h.2⟩
  have hprop : ∀ B' ∈ bases, (B' : Set E) ≠ X := fun B' h ↦
    coe_ne_of_rank_eq_four hX hfull h5 (hmem.1 h).1
  -- eight good bases: `±B` and `±B_i`, with `B_i` the base across the square `S_i` of `B`
  have h8 : 8 ≤ (bases.filter good).card := by
    have hsq := natCard_squares_add_charge hX hfull hc h5 hN hH hN₀5 hv
    rw [hu] at hsq
    obtain ⟨S₁, S₂, S₃, h12, h13, h23⟩ := exists_three_of_natCard_eq_three (by omega :
      Nat.card {S : Face X // S ≤ B ∧ S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4} = 3)
    obtain ⟨B₁, hB₁, hB₁6, hSB₁, hB₁B⟩ := exists_base_ne_of_square hX hfull hc h5 hτ hN hH hB4 hB6
      S₁.property.2.1 S₁.property.2.2 S₁.property.1
    obtain ⟨B₂, hB₂, hB₂6, hSB₂, hB₂B⟩ := exists_base_ne_of_square hX hfull hc h5 hτ hN hH hB4 hB6
      S₂.property.2.1 S₂.property.2.2 S₂.property.1
    obtain ⟨B₃, hB₃, hB₃6, hSB₃, hB₃B⟩ := exists_base_ne_of_square hX hfull hc h5 hτ hN hH hB4 hB6
      S₃.property.2.1 S₃.property.2.2 S₃.property.1
    -- sixteen twenty bases (f): the bases across distinct squares are distinct
    have hf : ∀ {S S' : {S : Face X // S ≤ B ∧ S.rank = 3 ∧
        (extremePoints ℝ (S : Set E)).ncard = 4}} {B' B'' : Face X}, S ≠ S' → B'.rank = 4 →
        B' ≠ B → S.val ≤ B' → S'.val ≤ B'' → B' ≠ B'' := by
      rintro S S' B' B'' hSS' hB' hB'B hSB' hS'B'' rfl
      exact hSS' (Subtype.ext (eq_of_le_of_le hX hB4 hB' hB'B S.property.2.1 S'.property.2.1
          S.property.1 hSB' S'.property.1
        hS'B''))
    have hA : ({B, B₁, B₂, B₃} : Finset (Face X)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair
        (hf h23 hB₂ hB₂B hSB₂ hSB₃)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hf h12 hB₁ hB₁B hSB₁ hSB₂, hf h13 hB₁ hB₁B hSB₁ hSB₃⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hB₁B.symm, hB₂B.symm, hB₃B.symm⟩
    -- each of `B, B_1, B_2, B_3` contains a square of `B`
    have hsqA : ∀ F ∈ ({B, B₁, B₂, B₃} : Finset (Face X)), ∃ S : Face X, S ≤ B ∧
        (extremePoints ℝ (S : Set E)).ncard = 4 ∧ S ≤ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro F (rfl | rfl | rfl | rfl)
      · exact ⟨S₁.val, S₁.property.1, S₁.property.2.2, S₁.property.1⟩
      · exact ⟨S₁.val, S₁.property.1, S₁.property.2.2, hSB₁⟩
      · exact ⟨S₂.val, S₂.property.1, S₂.property.2.2, hSB₂⟩
      · exact ⟨S₃.val, S₃.property.1, S₃.property.2.2, hSB₃⟩
    have hgood : ∀ F ∈ ({B, B₁, B₂, B₃} : Finset (Face X)), F ∈ bases.filter good := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      rintro F (rfl | rfl | rfl | rfl)
      · exact ⟨hmem.2 ⟨hB4, hB6⟩, hgB⟩
      · exact ⟨hmem.2 ⟨hB₁, hB₁6⟩,
          hcross hB4 hB6 hB₁ hB₁6 hB₁B S₁.property.2.1 S₁.property.2.2 S₁.property.1 hSB₁ hgB⟩
      · exact ⟨hmem.2 ⟨hB₂, hB₂6⟩,
          hcross hB4 hB6 hB₂ hB₂6 hB₂B S₂.property.2.1 S₂.property.2.2 S₂.property.1 hSB₂ hgB⟩
      · exact ⟨hmem.2 ⟨hB₃, hB₃6⟩,
          hcross hB4 hB6 hB₃ hB₃6 hB₃B S₃.property.2.1 S₃.property.2.2 S₃.property.1 hSB₃ hgB⟩
    have := two_mul_card_le hc hgood
      (fun F hF ↦ by
        rw [Finset.mem_filter] at hF ⊢
        exact ⟨hnegb F hF.1, hneg hF.2⟩)
      (fun F hF ↦ hprop F (Finset.mem_filter.1 (hgood F hF)).1)
      (fun F hF G hG ↦ by
        obtain ⟨S, hSB, hS4, hSF⟩ := hsqA F hF
        obtain ⟨S', hS'B, hS'4, hS'G⟩ := hsqA G hG
        exact (inter_nonempty_of_squares hX hB6 hS4 hS'4 hSB hS'B).mono
          (inter_subset_inter hSF hS'G))
    omega
  -- every base is good: a base `B*` that is not good gives four bases that are not good
  have hall : ∀ B' ∈ bases, good B' := by
    by_contra hbad
    simp only [not_forall] at hbad
    obtain ⟨Bs, hBs, hgs⟩ := hbad
    obtain ⟨hBs4, hBs6⟩ := hmem.1 hBs
    obtain ⟨S, hSBs, hS3, hS4⟩ := exists_square_of_base hX hfull hc h5 hN hH hBs4 hBs6
    obtain ⟨Bt, hBt4, hBt6, hSBt, hBtBs⟩ :=
      exists_base_ne_of_square hX hfull hc h5 hτ hN hH hBs4 hBs6 hS3 hS4 hSBs
    have hgt : ¬ good Bt := fun h ↦
      hgs (hcross hBt4 hBt6 hBs4 hBs6 hBtBs.symm hS3 hS4 hSBt hSBs h)
    have hsub : ∀ F ∈ ({Bs, Bt} : Finset (Face X)), F ∈ bases.filter (fun B' ↦ ¬ good B') ∧
        S ≤ F := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      rintro F (rfl | rfl)
      · exact ⟨⟨hBs, hgs⟩, hSBs⟩
      · exact ⟨⟨hmem.2 ⟨hBt4, hBt6⟩, hgt⟩, hSBt⟩
    have h4 := two_mul_card_le hc (fun F hF ↦ (hsub F hF).1)
      (fun F hF ↦ by
        rw [Finset.mem_filter] at hF ⊢
        exact ⟨hnegb F hF.1, fun h ↦ hF.2 (negFace_negFace hc F ▸ hneg h)⟩)
      (fun F hF ↦ hprop F (Finset.mem_filter.1 (hsub F hF).1).1)
      (fun F hF G hG ↦ (S.nonempty_of_rank_eq_add_one (k := 2) hS3).mono
        (subset_inter (hsub F hF).2 (hsub G hG).2))
    rw [Finset.card_pair hBtBs.symm] at h4
    have := Finset.card_filter_add_card_filter_not (s := bases) good
    omega
  -- no base contains `v`: the apex is not in the base, and a facet contains no antipodal points
  have hvB : ∀ B' ∈ bases, v ∉ (B' : Set E) := by
    intro B' hB' hvB'
    obtain ⟨N, w, hw, hN5, hB'N, hpyr⟩ := hall B' hB'
    have hwN : w ∈ (N : Set E) := by
      rw [hpyr.eq_convexHull]
      exact subset_convexHull ℝ _ (mem_insert w _)
    rcases hw with rfl | rfl
    · exact hpyr.notMem_affineSpan (subset_affineSpan ℝ _ hvB')
    · exact coe_ne_of_rank_eq_five hfull h5 hN5
        (hc.eq_of_mem_of_neg_mem N.isFaceOf (hB'N hvB') hwN)
  -- so `v` is the apex of every facet through it
  have hvX : v ∈ extremePoints ℝ X := N₀.isFaceOf.isExtreme.extremePoints_subset_extremePoints
    (show v ∈ extremePoints ℝ (N₀ : Set E) by rw [hv.extremePoints_eq]; exact mem_insert v _)
  refine ⟨v, hvX, fun F hF5 hvF ↦ ?_⟩
  obtain ⟨BF, -, hBF4, hBF6, ⟨a, ha⟩, -⟩ := hc.exists_base_of_sevenPyramids hX hfull h5 hN hH hF5
  have hvF' : v ∈ extremePoints ℝ (F : Set E) := F.isFaceOf.extremePoints_eq.ge ⟨hvF, hvX⟩
  rw [ha.extremePoints_eq] at hvF'
  rcases hvF' with rfl | hvBF
  · rw [degreeExcess, ha.natCard_edges_apex, hBF6]
    norm_num
  · exact absurd (extremePoints_subset hvBF) (hvB BF (hmem.2 ⟨hBF4, hBF6⟩))

end KalaiD5
