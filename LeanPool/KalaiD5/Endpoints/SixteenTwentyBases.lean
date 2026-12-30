/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.LocalGeometry.SevenPyramidSquares
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.Rigidity.MiddleStress

/-!
# Bases, squares and apices on a shore of seven-vertex pyramids

Parts (c) and (f) are inline in the proof of sixteen twenty apex.

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with
* (P1) `hN`: every facet `N` has seven vertices, is a pyramid, and has charge `u_N ∈ {1, 2}`;
* (P2) `hH`: at most two antipodal pairs of facets have charge `u ≥ 2`;
* (P3) `hτ`, in (d) and (e) only: `τ(X) ≤ 2`.

A *base* is a ridge (a face of rank `4`) with six vertices, a *square* a `2`-face (a face of
rank `3`) with four vertices.

* (a) `CentralAt.ncard_twoFace_ne_five_of_sevenPyramids`: no `2`-face is a pentagon. A `2`-face
  `C` lies in at least three facets (`PolytopeSet.three_le_natCard_facets_ge_twoFace`), no two of
  them antipodal (`C ⊆ N ∩ -N = ∅` is impossible), so by (P2) one of them has `u = 1`, and
  `IsPyramid.ncard_twoFace_ne_five_of_charge_eq_one` applies to it.
* (b) `CentralAt.exists_base_of_sevenPyramids`: a facet `N` is the pyramid over a base `B ≤ N`,
  the only base in `N` (`IsPyramid.ncard_facet_le_five_of_seven` with (a)).
  `CentralAt.natCard_bases_of_sevenPyramids`: every base lies in exactly two facets
  (`PolytopeSet.natCard_facets_ge_ridge`), so twenty facets give ten bases.
* (d) `CentralAt.natCard_bases_ge_square_of_sevenPyramids`: if `τ(X) ≤ 2`, a square `S` lies in
  exactly two bases. Let `ℓ`, `q`, `β` be the numbers of facets, ridges and bases through `S`. The
  base of a facet `N ⊇ S` contains `S` (`IsPyramid.subset_and_exists_lateral_of_square`), so
  double counting the pairs (base, facet) gives `ℓ = 2 β`; the diamond property
  (`Face.ncard_Ioo_eq_two`) and the pairs (ridge, facet) give `2 ℓ = 2 q`; and
  middle stress (`two_mul_mul_le_toricTau`, `finrank_le_natCard_rank_four_ge_add_two`)
  gives `3 ≤ q ≤ 4`.
* (e) `CentralAt.exists_apex_opposite_of_sevenPyramids`: let `N` be the pyramid over a base `B`
  with apex `a`, and `S ≤ B` a square in a second base `B'`. The lateral ridge
  `L = conv (S ∪ {a})` of `N` lies in a second facet `N'`
  (`CentralAt.existsUnique_ridge_neighbour`);
  the apex of `N'` is a vertex of `L` outside the base of `N'`, which contains `S`, so it is `a`;
  the base of `N'` is not `B` (else `N' = conv (B ∪ {a}) = N`), so it is `B'` by (d).

Double counting is `Finset.card_mul_eq_card_mul` on the finite type of faces. No hypothesis
supplies a base, an apex, an incidence or a count of the objects counted here.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- Double counting on the faces of a polytope: if every face with `p` lies above exactly `m`
faces with `q`, and every face with `q` lies below exactly `n` faces with `p`, then
`#{p} * m = #{q} * n`. -/
private theorem natCard_mul_eq_natCard_mul (hX : PolytopeSet X) (p q : Face X → Prop) {m n : ℕ}
    (hm : ∀ N, p N → Nat.card {B : Face X // q B ∧ B ≤ N} = m)
    (hn : ∀ B, q B → Nat.card {N : Face X // p N ∧ B ≤ N} = n) :
    Nat.card {N : Face X // p N} * m = Nat.card {B : Face X // q B} * n := by
  classical
  have := hX.finite_face
  have : Fintype (Face X) := Fintype.ofFinite _
  have key := Finset.card_mul_eq_card_mul (fun N B : Face X ↦ B ≤ N)
    (s := Finset.univ.filter p) (t := Finset.univ.filter q) (m := m) (n := n)
    (fun N hN ↦ by
      rw [← hm N (Finset.mem_filter.1 hN).2, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.bipartiteAbove, Finset.filter_filter])
    (fun B hB ↦ by
      rw [← hn B (Finset.mem_filter.1 hB).2, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.bipartiteBelow, Finset.filter_filter])
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- A face of rank `5` (a facet, when `X` is five-dimensional) spans four dimensions. -/
private theorem finrank_vectorSpan_facet {N : Face X} (hN5 : N.rank = 5) :
    finrank ℝ (vectorSpan ℝ (N : Set E)) = 4 :=
  N.finrank_vectorSpan_of_rank_eq_add_one hN5

/-- A full-dimensional set in a five-dimensional space spans five dimensions. -/
private theorem finrank_vectorSpan_eq_five (hfull : FullDim X) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- A ridge lies in exactly two facets (ridge neighbours), in the form used for counting. -/
private theorem natCard_facets_ge_ridge' (hX : PolytopeSet X) (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) (p : Face X → Prop) {R : Face X} (hR : R.rank = 4)
    (hp : ∀ N : Face X, R ≤ N → N.rank = 5 → p N) :
    Nat.card {N : Face X // (p N ∧ N.rank = 5) ∧ R ≤ N} = 2 := by
  rw [← hX.natCard_facets_ge_ridge (k := 3) (by rw [finrank_vectorSpan_eq_five hfull h5]) R hR]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun N ↦
    ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hp N h.1 h.2, h.2⟩, h.1⟩⟩)

/-- Through a `2`-face of `X` there is a facet of charge `1` (proof of
sixteen twenty bases (a)): the facets through `C` are at least three, pairwise not
antipodal, and at most two antipodal pairs have charge at least `2`. -/
private theorem exists_facet_charge_eq_one_of_sevenPyramids [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {C : Face X} (hC : C.rank = 3) :
    ∃ N : Face X, N.rank = 5 ∧ C ≤ N ∧ charge (N : Set E) = 1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have h3 := hX.three_le_natCard_facets_ge_twoFace h5 (c := 0)
    (by simpa using hc.core_zero hX hfull) C hC
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hdX := finrank_vectorSpan_eq_five hfull h5
  have hCne : (C : Set E).Nonempty := C.nonempty_of_rank_eq_add_one (k := 2) hC
  let f : {F : Face X // C ≤ F ∧ F.rank = 5} → {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} :=
    fun F ↦ ⟨Quotient.mk _ ⟨F.val, F.property.2⟩, by
      change 2 ≤ charge ((F.val : Face X) : Set E)
      rcases (hN F.val F.property.2).2.2 with h | h
      · exact absurd h (hno F.val F.property.2 F.property.1)
      · omega⟩
  have hf : Function.Injective f := by
    rintro ⟨F, hCF, hF⟩ ⟨G, hCG, hG⟩ hfg
    rcases Quotient.exact (congrArg Subtype.val hfg) with h | h
    · exact Subtype.ext (SetLike.coe_injective h.symm)
    · exfalso
      have hFX := F.coe_ne_of_rank_eq_finrank (by rw [hF, hdX]) (by omega)
      have h0 := hc.inter_neg_eq_empty F.isFaceOf hFX
      obtain ⟨x, hx⟩ := hCne
      have hxG : x ∈ (G : Set E) := hCG hx
      rw [h] at hxG
      exact (h0 ▸ (⟨hCF hx, hxG⟩ : x ∈ (F : Set E) ∩ -(F : Set E)) : x ∈ (∅ : Set E))
  have := Nat.card_le_card_of_injective f hf
  omega

/-- A face of a face `N` of `X`, as a face of `X`, has the same rank. -/
private theorem rank_toFace {N : Face X} (C : Face (N : Set E)) :
    (⟨C, C.isFaceOf.trans N.isFaceOf⟩ : Face X).rank = C.rank :=
  Face.rank_eq_of_coe_eq rfl

/-! ### Sixteen twenty bases (a) -/

/-- **Sixteen twenty bases (a)**: under (P1) and (P2), no `2`-face of `X` is a pentagon.
Through a `2`-face `C` there is a facet `N` with `u_N = 1`, a seven-vertex pyramid, and no
`2`-face of `N` is a pentagon (`IsPyramid.ncard_twoFace_ne_five_of_charge_eq_one`). -/
theorem CentralAt.ncard_twoFace_ne_five_of_sevenPyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {C : Face X} (hC : C.rank = 3) : (extremePoints ℝ (C : Set E)).ncard ≠ 5 := by
  obtain ⟨N, hN5, hCN, hu⟩ :=
    exists_facet_charge_eq_one_of_sevenPyramids hX hfull hc h5 hN hH hC
  obtain ⟨h7, ⟨R, a, hpyr⟩, -⟩ := hN N hN5
  exact hpyr.ncard_twoFace_ne_five_of_charge_eq_one (finrank_vectorSpan_facet hN5) h7 hu
    (C := ⟨C, C.isFaceOf.of_subset N.isFaceOf hCN⟩) ((Face.rank_eq_of_coe_eq rfl).trans hC)

/-! ### Sixteen twenty bases (b) -/

/-- **Sixteen twenty bases (b)**, the base of a facet: under (P1) and (P2), every facet `N`
of `X` is the pyramid over a ridge `B ≤ N` with six vertices, and `B` is the only ridge of `X` in
`N` with six vertices. The base `R` of the pyramid of (P1) has six vertices
(pyramid faces (a)); every other facet of `N` has at most five
(`IsPyramid.ncard_facet_le_five_of_seven`, with (a)). -/
theorem CentralAt.exists_base_of_sevenPyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {N : Face X} (hN5 : N.rank = 5) :
    ∃ B : Face X, B ≤ N ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6 ∧
      (∃ a : E, IsPyramid (N : Set E) (B : Set E) a) ∧
      ∀ B' : Face X, B' ≤ N → B'.rank = 4 → (extremePoints ℝ (B' : Set E)).ncard = 6 →
        B' = B := by
  obtain ⟨h7, ⟨R, a, hpyr⟩, -⟩ := hN N hN5
  have h4 := finrank_vectorSpan_facet hN5
  have h6 : (extremePoints ℝ R).ncard = 6 := by
    have h := hpyr.extremePoints_eq
    rw [h, Set.ncard_insert_of_notMem
      (fun hx ↦ hpyr.notMem_affineSpan (subset_affineSpan ℝ R (extremePoints_subset hx)))
      hpyr.polytopeSet.extremePoints_finite] at h7
    omega
  have hR : R.Nonempty :=
    (Set.nonempty_of_ncard_ne_zero (s := extremePoints ℝ R) (by omega)).mono extremePoints_subset
  have hR3 := hpyr.finrank_vectorSpan hR
  let B : Face X := ⟨R, hpyr.isFaceOf.trans N.isFaceOf⟩
  have hB : B.rank = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one B hR
    change B.rank = finrank ℝ (vectorSpan ℝ R) + 1 at this
    omega
  have hno5 : ∀ C : Face (N : Set E), C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard ≠ 5 :=
    fun C hC ↦ hc.ncard_twoFace_ne_five_of_sevenPyramids hX hfull h5 hN hH
      ((rank_toFace C).trans hC)
  refine ⟨B, hpyr.isFaceOf.isExtreme.subset, hB, h6, ⟨a, hpyr⟩, fun B' hB'N hB' hB'6 ↦ ?_⟩
  by_contra hne
  have hle := hpyr.ncard_facet_le_five_of_seven h4 h7 hno5
    (K := ⟨B', B'.isFaceOf.of_subset N.isFaceOf hB'N⟩) ((Face.rank_eq_of_coe_eq rfl).trans hB')
    (fun h ↦ hne (SetLike.coe_injective h))
  change (extremePoints ℝ (B' : Set E)).ncard ≤ 5 at hle
  omega

/-- A facet `N` contains exactly one base with a property `p`, if its base (from (b)) has `p`:
used with `p = True` for the number of bases and with `p B = (S ≤ B)` for a square `S ≤ N`. -/
private theorem natCard_bases_le_facet [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) (p : Face X → Prop)
    {N : Face X} (hN5 : N.rank = 5)
    (hp : ∀ B : Face X, B ≤ N → B.rank = 4 → (extremePoints ℝ (B : Set E)).ncard = 6 →
      (∃ a : E, IsPyramid (N : Set E) (B : Set E) a) → p B) :
    Nat.card {B : Face X //
      (p B ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6) ∧ B ≤ N} = 1 := by
  obtain ⟨B, hBN, hB, hB6, hpyr, huniq⟩ := hc.exists_base_of_sevenPyramids hX hfull h5 hN hH hN5
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y ↦ Subtype.ext ?_⟩,
    ⟨⟨B, ⟨hp B hBN hB hB6 hpyr, hB, hB6⟩, hBN⟩⟩⟩
  rw [huniq x.val x.property.2 x.property.1.2.1 x.property.1.2.2,
      huniq y.val y.property.2 y.property.1.2.1 y.property.1.2.2]

/-- **Sixteen twenty bases (b)**, the number of bases: under (P1) and (P2), if `X` has twenty
facets, it has exactly ten ridges with six vertices. Each facet contains exactly one base, and each
base lies in exactly two facets (ridge neighbours). -/
theorem CentralAt.natCard_bases_of_sevenPyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hm : fv X 5 = 20)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2) :
    Nat.card {B : Face X // B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6} = 10 := by
  have key := natCard_mul_eq_natCard_mul hX (fun N : Face X ↦ True ∧ N.rank = 5)
    (fun B : Face X ↦ True ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6) (m := 1)
    (n := 2) (fun N hN5 ↦ natCard_bases_le_facet hX hfull hc h5 hN hH (fun _ ↦ True) hN5.2
      fun _ _ _ _ _ ↦ trivial)
    (fun B hB ↦ natCard_facets_ge_ridge' hX hfull h5 (fun _ ↦ True) hB.2.1 fun _ _ _ ↦ trivial)
  have h1 : Nat.card {N : Face X // True ∧ N.rank = 5} = 20 := by
    have : Nat.card {N : Face X // N.rank = 5} = 20 := by exact_mod_cast hm
    rw [← this]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩)
  have h2 : Nat.card {B : Face X // True ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6} =
      Nat.card {B : Face X // B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩)
  omega

/-! ### Sixteen twenty bases (d) -/

/-- A square `S` of `X` in a seven-vertex facet `N` lies in the base `B` of `N`
(`IsPyramid.subset_and_exists_lateral_of_square`). -/
private theorem le_base_of_square {N S B : Face X} {a : E}
    (h7 : (extremePoints ℝ (N : Set E)).ncard = 7) (hN5 : N.rank = 5) (hSN : S ≤ N)
    (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4)
    (ha : IsPyramid (N : Set E) (B : Set E) a) : S ≤ B :=
  (ha.subset_and_exists_lateral_of_square (finrank_vectorSpan_facet hN5) h7
    (S := ⟨S, S.isFaceOf.of_subset N.isFaceOf hSN⟩) ((Face.rank_eq_of_coe_eq rfl).trans hS)
    hS4).1

/-- The diamond property (cnt in diamond): between a `2`-face `S` and a facet `N ⊇ S` of a
five-dimensional `X` there are exactly two ridges. -/
private theorem natCard_ridges_between (hX : PolytopeSet X) {S N : Face X} (hSN : S ≤ N)
    (hS : S.rank = 3) (hN5 : N.rank = 5) :
    Nat.card {R : Face X // (S ≤ R ∧ R.rank = 4) ∧ R ≤ N} = 2 := by
  obtain ⟨h2, hmid⟩ := Face.ncard_Ioo_eq_two hX hSN (by omega)
  rw [← h2, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun R ↦
    ⟨fun ⟨⟨hSR, hR⟩, hRN⟩ ↦ ⟨lt_of_le_of_ne hSR (by rintro rfl; omega),
      lt_of_le_of_ne hRN (by rintro rfl; omega)⟩,
    fun h ↦ ⟨⟨h.1.le, by have := hmid R h; omega⟩, h.2.le⟩⟩)

/-- **Sixteen twenty bases (d)**: under (P1), (P2) and `τ(X) ≤ 2`, every square `S` of `X`
lies in exactly two ridges with six vertices. With `ℓ`, `q`, `β` the numbers of facets, ridges and
bases through `S`: each facet `N ⊇ S` contains exactly one base, its base, which contains `S`, and
each base lies in two facets, so `ℓ = 2 β`; each facet `N ⊇ S` contains two ridges through `S`
(cnt in diamond), and each ridge lies in two facets, so `ℓ = q`. middle stress gives
`2 (q - 3) ≤ τ(X) ≤ 2` and `5 ≤ q + 2`, so `3 ≤ 2 β ≤ 4`. -/
theorem CentralAt.natCard_bases_ge_square_of_sevenPyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hτ : toricTau X ≤ 2)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {S : Face X} (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4) :
    Nat.card {B : Face X // S ≤ B ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6} = 2 := by
  have hβ := natCard_mul_eq_natCard_mul hX (fun N : Face X ↦ S ≤ N ∧ N.rank = 5)
    (fun B : Face X ↦ S ≤ B ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6) (m := 1)
    (n := 2)
    (fun N hSN ↦ natCard_bases_le_facet hX hfull hc h5 hN hH (fun B ↦ S ≤ B) hSN.2
      fun _ _ _ _ ⟨_, ha⟩ ↦ le_base_of_square (hN N hSN.2).1 hSN.2 hSN.1 hS hS4 ha)
    (fun B hB ↦ natCard_facets_ge_ridge' hX hfull h5 (fun N ↦ S ≤ N) hB.2.1
      fun _ hBN _ ↦ hB.1.trans hBN)
  have hq := natCard_mul_eq_natCard_mul hX (fun N : Face X ↦ S ≤ N ∧ N.rank = 5)
    (fun R : Face X ↦ S ≤ R ∧ R.rank = 4) (m := 2) (n := 2)
    (fun N hSN ↦ natCard_ridges_between hX hSN.1 hS hSN.2)
    (fun R hR ↦ natCard_facets_ge_ridge' hX hfull h5 (fun N ↦ S ≤ N) hR.2
      fun _ hRN _ ↦ hR.1.trans hRN)
  have hτ1 := hX.two_mul_mul_le_toricTau hfull hc h5 S hS
  have hq3 := hX.finrank_le_natCard_rank_four_ge_add_two S hS
  rw [hS4] at hτ1
  rw [finrank_vectorSpan_eq_five hfull h5] at hq3
  norm_num at hτ1
  omega

/-! ### Sixteen twenty bases (e) -/

/-- **Sixteen twenty bases (e)** (propagation of the apex): under (P1), (P2) and
`τ(X) ≤ 2`, let the facet `N` be the pyramid over a base `B` with apex `a`, and let `S ≤ B` be a
square lying in a second base `B' ≠ B`. Then some facet `N' ⊇ B'` is the pyramid over `B'` with
apex `a`. The lateral ridge `L = conv (S ∪ {a})` of `N`
(`IsPyramid.subset_and_exists_lateral_of_square`)
lies in a second facet `N'` (ridge neighbours). The base of `N'` contains `S`; `L` has five
vertices, so it is not that base and contains the apex `a'` of `N'` (pyramid faces), a vertex
of `L` outside `S`, so `a' = a`. The base of `N'` is not `B`, as `N' ≠ N = conv (B ∪ {a})`, so it
is `B'` by (d). -/
theorem CentralAt.exists_apex_opposite_of_sevenPyramids [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hτ : toricTau X ≤ 2)
    (hN : ∀ N : Face X, N.rank = 5 → (extremePoints ℝ (N : Set E)).ncard = 7 ∧
      (∃ (R : Set E) (a : E), IsPyramid (N : Set E) R a) ∧
      (charge (N : Set E) = 1 ∨ charge (N : Set E) = 2))
    (hH : Nat.card {π : AntipodalPairs X 5 // 2 ≤ pairCharge π} ≤ 2)
    {N B B' S : Face X} (hN5 : N.rank = 5) (hBN : B ≤ N) (hB : B.rank = 4)
    (hB6 : (extremePoints ℝ (B : Set E)).ncard = 6) (hB' : B'.rank = 4)
    (hB'6 : (extremePoints ℝ (B' : Set E)).ncard = 6) (hBB' : B' ≠ B) (hS : S.rank = 3)
    (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4) (hSB : S ≤ B) (hSB' : S ≤ B') {a : E}
    (ha : IsPyramid (N : Set E) (B : Set E) a) :
    ∃ N' : Face X, N'.rank = 5 ∧ B' ≤ N' ∧ IsPyramid (N' : Set E) (B' : Set E) a := by
  obtain ⟨h7, -, -⟩ := hN N hN5
  have hSN : S ≤ N := hSB.trans hBN
  -- the lateral ridge `L = conv (S ∪ {a})` of `N`
  obtain ⟨-, L, hL4, hSL, hLext⟩ := ha.subset_and_exists_lateral_of_square
    (finrank_vectorSpan_facet hN5) h7 (S := ⟨S, S.isFaceOf.of_subset N.isFaceOf hSN⟩)
    ((Face.rank_eq_of_coe_eq rfl).trans hS) hS4
  replace hLext : extremePoints ℝ (L : Set E) = insert a (extremePoints ℝ (S : Set E)) := hLext
  let L' : Face X := ⟨L, L.isFaceOf.trans N.isFaceOf⟩
  have hL' : L'.rank = 4 := (rank_toFace L).trans hL4
  have hLN : L' ≤ N := L.isFaceOf.isExtreme.subset
  -- the second facet `N'` through `L`, with base `B''` and apex `a'`
  obtain ⟨N', ⟨hN'5, hLN', hN'N⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull
    (by omega) (by rw [hN5, h5]) (by rw [hL', h5]) hLN
  rw [h5] at hN'5
  obtain ⟨B'', hB''N', hB''4, hB''6, ⟨a', ha'⟩, -⟩ :=
    hc.exists_base_of_sevenPyramids hX hfull h5 hN hH hN'5
  obtain ⟨h7', -, -⟩ := hN N' hN'5
  have hSN' : S ≤ N' := (show S ≤ L' from hSL).trans hLN'
  have hSB'' : S ≤ B'' := le_base_of_square h7' hN'5 hSN' hS hS4 ha'
  -- `L` has five vertices
  have haS : a ∉ (S : Set E) := fun h ↦ ha.notMem_affineSpan (subset_affineSpan ℝ _ (hSB h))
  have hL5 : (extremePoints ℝ (L : Set E)).ncard = 5 := by
    rw [hLext, Set.ncard_insert_of_notMem (fun h ↦ haS (extremePoints_subset h))
      ((S.isFaceOf.polytopeSet hX).extremePoints_finite)]
    omega
  -- `L`, a facet of `N'` other than its base, contains the apex `a'`
  let L'' : Face (N' : Set E) := ⟨L, L'.isFaceOf.of_subset N'.isFaceOf hLN'⟩
  have ha'L : a' ∈ (L : Set E) := by
    by_contra h
    have hLB := ha'.eq_of_rank_eq_of_notMem L''
      (by rw [finrank_vectorSpan_facet hN'5]; exact (Face.rank_eq_of_coe_eq rfl).trans hL4) h
    change (L : Set E) = B'' at hLB
    rw [hLB] at hL5
    omega
  -- `a'` is a vertex of `L` outside `S ⊆ B''`, so `a' = a`
  have ha'a : a' = a := by
    have hv : a' ∈ extremePoints ℝ (L : Set E) := by
      have h := L''.isFaceOf.extremePoints_eq
      change extremePoints ℝ (L : Set E) = (L : Set E) ∩ extremePoints ℝ (N' : Set E) at h
      rw [h, ha'.extremePoints_eq]
      exact ⟨ha'L, mem_insert a' _⟩
    rw [hLext] at hv
    rcases hv with h | h
    · exact h
    · exact absurd (subset_affineSpan ℝ _ (hSB'' (extremePoints_subset h))) ha'.notMem_affineSpan
  subst ha'a
  -- the base `B''` of `N'` is not `B`, since `N' ≠ N`; so it is `B'`, by (d)
  have hB''B : B'' ≠ B := by
    rintro rfl
    exact hN'N (SetLike.coe_injective (ha'.eq_convexHull.trans ha.eq_convexHull.symm))
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (⟨B, hSB, hB, hB6⟩ :
    {B : Face X // S ≤ B ∧ B.rank = 4 ∧ (extremePoints ℝ (B : Set E)).ncard = 6})).1
    (hc.natCard_bases_ge_square_of_sevenPyramids hX hfull h5 hτ hN hH hS hS4)
  have e1 := hy ⟨B', hSB', hB', hB'6⟩ fun h ↦ hBB' (congrArg Subtype.val h)
  have e2 := hy ⟨B'', hSB'', hB''4, hB''6⟩ fun h ↦ hB''B (congrArg Subtype.val h)
  obtain rfl : B'' = B' := congrArg Subtype.val (e2.trans e1.symm)
  exact ⟨N', hN'5, hB''N', ha'⟩

end KalaiD5
