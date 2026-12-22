/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceSupports

/-!
# Sign counts at a source and its triangular squares

Parts (c), (d) of source signs are in `KalaiD5.Endpoints.SourceSignCounts2`.

Notation as in `KalaiD5.Endpoints.SourceSupports`: `X` is a full-dimensional five-polytope centred
at `0`, `F` a facet of type `A = Δ₃ × Δ₁` (a *source*) and, when `f₀ X = 18`, `{w, -w}` its omitted
pair. The *prism ridges* of `F` are its four ridges with six vertices; the *target* of a prism ridge
`R` is the facet `G ≠ F` through `R` (`CentralAt.existsUnique_ridge_neighbour`), and the sign of `R`
is `+`, `-` or `0` according as `w ∈ G`, `-w ∈ G` or neither. A *square* of `F` is a face `C ≤ F` of
rank `3` with four vertices, and `T` is the number of squares of `F` with a triangular link
(`facetMult X C = 3`).

The count of `T` rests on the bijection `C ↦ {prism ridges of F through C}` from the squares of `F`
onto the two-element sets of prism ridges, with inverse `{R, R'} ↦ R ∩ R'` (source labels
(a), `PolytopeSet.exists_square_eq_inter_of_typeA`); under it the squares with triangular links are
the pairs of equal nonzero sign (`CentralAt.facetMult_inter_eq_three_iff`).

* `sourceSignCount F w` (source signs (a)): `n₊ = sourceSignCount F w`,
  `n₋ = sourceSignCount F (-w)`.
* `PolytopeSet.natCard_squares_of_typeA`: a facet of type `A` has six squares, counted in `X`.
* (b) `CentralAt.natCard_triangularSquares`, `CentralAt.natCard_triangularSquares_mem`,
  `CentralAt.exists_ridge_of_natCard_triangularSquares_eq_three`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **Source signs (a)**: the number of prism ridges `R` of the facet `F` (ridges `R ≤ F` with
six vertices) whose target, the facet `G ≠ F` through `R`, contains `w`. For a source `F` with
omitted pair `{w, -w}`, `n₊ = sourceSignCount F w` is the number of labels of sign `+` and
`n₋ = sourceSignCount F (-w)` the number of labels of sign `-`. -/
noncomputable def sourceSignCount (F : Face X) (w : E) : ℕ :=
  Nat.card {R : Face X // R.rank = 4 ∧ R ≤ F ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧
    ∃ G : Face X, G.rank = 5 ∧ R ≤ G ∧ G ≠ F ∧ w ∈ (G : Set E)}

/-! ### Private definitions and helpers -/

/-- The prism ridges of `F`: its ridges with six vertices. -/
private def prismRidges (F : Face X) : Set (Face X) :=
  {R | R.rank = 4 ∧ R ≤ F ∧ (extremePoints ℝ (R : Set E)).ncard = 6}

/-- The prism ridges of `F` whose target contains `x`. -/
private def signedRidges (F : Face X) (x : E) : Set (Face X) :=
  {R | R.rank = 4 ∧ R ≤ F ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧
    ∃ G : Face X, G.rank = 5 ∧ R ≤ G ∧ G ≠ F ∧ x ∈ (G : Set E)}

/-- The squares of `F`: its faces of rank `3` with four vertices. -/
private def squares (F : Face X) : Set (Face X) :=
  {C | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4}

/-- The squares of `F` with a triangular link. -/
private def triangularSquares (F : Face X) : Set (Face X) :=
  {C | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) = 3}

/-- The prism ridges of `F` through `C`. -/
private def ridgesThrough (F C : Face X) : Set (Face X) :=
  {R ∈ prismRidges F | C ≤ R}

private theorem sourceSignCount_eq (F : Face X) (x : E) :
    sourceSignCount F x = (signedRidges F x).ncard :=
  Nat.card_coe_set_eq (signedRidges F x)

private theorem signedRidges_subset (F : Face X) (x : E) : signedRidges F x ⊆ prismRidges F :=
  fun _ hR ↦ ⟨hR.1, hR.2.1, hR.2.2.1⟩

/-- The faces of `X` contained in the face `F` with a property `q` are counted as faces of `F`
(`Face.ofFace`). -/
private theorem ncard_le_and (F : Face X) (q : Face X → Prop) :
    {K : Face X | K ≤ F ∧ q K}.ncard = Nat.card {K : Face (F : Set E) // q (F.ofFace K)} := by
  have himg : {K : Face X | K ≤ F ∧ q K} = F.ofFace '' {K | q (F.ofFace K)} := by
    ext K
    constructor
    · rintro ⟨hKF, hK⟩
      obtain ⟨K', rfl⟩ := Face.exists_ofFace_eq F K hKF
      exact ⟨K', hK, rfl⟩
    · rintro ⟨K', hK, rfl⟩
      exact ⟨K'.isFaceOf.isExtreme.subset, hK⟩
  rw [himg, (Face.ofFace_injective F).injOn.ncard_image, ← Nat.card_coe_set_eq]
  rfl

/-- A facet of a full-dimensional five-polytope is proper. -/
private theorem coe_ne_of_rank (hfull : FullDim X) (h5 : finrank ℝ E = 5) {G : Face X}
    (hG : G.rank = 5) : (G : Set E) ≠ X := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  exact G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)

/-- A ridge `R` of the facet `F` has a target: a facet `G ≠ F` through `R`. -/
private theorem exists_target (hX : PolytopeSet X) (hfull : FullDim X) (h5 : finrank ℝ E = 5)
    {F R : Face X} (hF : F.rank = 5) (hR : R.rank = 4) (hRF : R ≤ F) :
    ∃ G : Face X, G.rank = 5 ∧ R ≤ G ∧ G ≠ F := by
  obtain ⟨G, ⟨hG, hRG, hGF⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull (by omega)
    (F := F) (R := R) (by omega) (by omega) hRF
  exact ⟨G, by omega, hRG, hGF⟩

/-- The target `G` of a ridge `R` of `F` is the only facet `≠ F` through `R`, so some facet `≠ F`
through `R` contains `x` iff `G` does. -/
private theorem exists_target_mem_iff (hX : PolytopeSet X) (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) {F R G : Face X} (hF : F.rank = 5) (hR : R.rank = 4) (hRF : R ≤ F)
    (hG : G.rank = 5) (hRG : R ≤ G) (hGF : G ≠ F) {x : E} :
    (∃ G' : Face X, G'.rank = 5 ∧ R ≤ G' ∧ G' ≠ F ∧ x ∈ (G' : Set E)) ↔ x ∈ (G : Set E) := by
  obtain ⟨N, -, hN⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull (by omega)
    (F := F) (R := R) (by omega) (by omega) hRF
  refine ⟨fun ⟨G', hG', hRG', hG'F, hx⟩ ↦ ?_, fun hx ↦ ⟨G, hG, hRG, hGF, hx⟩⟩
  rwa [hN G ⟨by omega, hRG, hGF⟩, ← hN G' ⟨by omega, hRG', hG'F⟩]

/-- No prism ridge has both signs: its target contains at most one of `w, -w`. -/
private theorem disjoint_signedRidges (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 5) (w : E) :
    Disjoint (signedRidges F w) (signedRidges F (-w)) := by
  refine disjoint_left.2 fun R ⟨hR, hRF, _, G, hG, hRG, hGF, hwG⟩ ⟨_, _, _, hneg⟩ ↦ ?_
  have hwG' := (exists_target_mem_iff hX hfull h5 hF hR hRF hG hRG hGF).1 hneg
  exact coe_ne_of_rank hfull h5 hG (hc.eq_of_mem_of_neg_mem G.isFaceOf hwG hwG')

/-- A facet of type `A` has four prism ridges (type A ridges (a)). -/
private theorem ncard_prismRidges (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    (prismRidges F).ncard = 4 := by
  have h : prismRidges F =
      {R : Face X | R ≤ F ∧ (R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6)} :=
    Set.ext fun _ ↦ ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c⟩, fun ⟨b, a, c⟩ ↦ ⟨a, b, c⟩⟩
  rw [h, ncard_le_and]
  exact (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.1

/-- A square `C` of a source `F` lies in exactly two prism ridges `P ≠ P'` of `F`, and
`P ∩ P' = C` (nine pair source (b)). -/
private theorem ridgesThrough_eq_pair (hX : PolytopeSet X) {F C : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hC : C ∈ squares F) :
    ∃ P P' : Face X, P ≠ P' ∧ ridgesThrough F C = {P, P'} ∧ (P : Set E) ∩ P' = C := by
  obtain ⟨P, P', hPP', hP, hP', hCP, hCP', hPF, hP'F, hP6, hP'6, hPP'C, -, huniq⟩ :=
    hX.exists_prismRidges_of_square hF hA hC.1 hC.2.2 hC.2.1
  refine ⟨P, P', hPP', Set.ext fun R ↦ ⟨fun ⟨⟨hR, hRF, _⟩, hCR⟩ ↦ huniq R hR hCR hRF, ?_⟩, hPP'C⟩
  rintro (rfl | rfl)
  exacts [⟨⟨hP, hPF, hP6⟩, hCP⟩, ⟨⟨hP', hP'F, hP'6⟩, hCP'⟩]

/-- **Source labels (a)**, as a bijection: `C ↦ {prism ridges of F through C}` maps the squares
of a source `F` bijectively onto the two-element sets of prism ridges of `F`. -/
private theorem bijOn_ridgesThrough (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    BijOn (ridgesThrough F) (squares F) {t | t ⊆ prismRidges F ∧ t.ncard = 2} := by
  have := hX.finite_face
  refine ⟨fun C hC ↦ ⟨sep_subset _ _, ?_⟩, fun C hC C' hC' h ↦ ?_, fun t ⟨htQ, ht2⟩ ↦ ?_⟩
  · obtain ⟨P, P', hPP', h, -⟩ := ridgesThrough_eq_pair hX hF hA hC
    rw [h, ncard_pair hPP']
  · -- a square is the intersection of the two prism ridges through it
    have key : ∀ {C C' : Face X}, C ∈ squares F → ridgesThrough F C = ridgesThrough F C' →
        C' ≤ C := by
      intro C C' hC h x hx
      obtain ⟨P, P', -, hP, hPP'C⟩ := ridgesThrough_eq_pair hX hF hA hC
      have h₁ : P ∈ ridgesThrough F C' := by rw [← h, hP]; exact mem_insert _ _
      have h₂ : P' ∈ ridgesThrough F C' := by rw [← h, hP]; exact mem_insert_of_mem _ rfl
      have hx' : x ∈ (P : Set E) ∩ P' := ⟨h₁.2 hx, h₂.2 hx⟩
      rwa [hPP'C] at hx'
    exact le_antisymm (key hC' h.symm) (key hC h)
  · obtain ⟨R, R', hRR', rfl⟩ := ncard_eq_two.1 ht2
    have hR := htQ (mem_insert _ _)
    have hR' := htQ (mem_insert_of_mem _ rfl)
    obtain ⟨C, hC, hC4, hCRR, -⟩ := hX.exists_square_eq_inter_of_typeA hF hA hR.1 hR'.1 hR.2.1
      hR'.2.1 hR.2.2 hR'.2.2 hRR'
    have hCR : C ≤ R := fun x hx ↦ (show x ∈ (R : Set E) ∩ R' from hCRR ▸ hx).1
    have hCR' : C ≤ R' := fun x hx ↦ (show x ∈ (R : Set E) ∩ R' from hCRR ▸ hx).2
    have hCs : C ∈ squares F := ⟨hC, hCR.trans hR.2.1, hC4⟩
    obtain ⟨P, P', hPP', h, -⟩ := ridgesThrough_eq_pair hX hF hA hCs
    refine ⟨C, hCs, (eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)).symm⟩
    · exact insert_subset ⟨hR, hCR⟩ (singleton_subset_iff.2 ⟨hR', hCR'⟩)
    · rw [h, ncard_pair hPP', ncard_pair hRR']

/-- **Source signs (a)**, read on the pair of prism ridges through a square `C` of the source
`F`: `C` has a triangular link iff both prism ridges through it have sign `+` or both have sign `-`.
-/
private theorem facetMult_eq_three_iff_subset (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {w : E} (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {C : Face X} (hC : C ∈ squares F) :
    facetMult X (C : Set E) = 3 ↔
      ridgesThrough F C ⊆ signedRidges F w ∨ ridgesThrough F C ⊆ signedRidges F (-w) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨P, P', hPP', h, hPP'C⟩ := ridgesThrough_eq_pair hX hF hA hC
  have hP : P ∈ prismRidges F := (show P ∈ ridgesThrough F C by rw [h]; exact mem_insert _ _).1
  have hP' : P' ∈ prismRidges F :=
    (show P' ∈ ridgesThrough F C by rw [h]; exact mem_insert_of_mem _ rfl).1
  obtain ⟨G, hG, hPG, hGF⟩ := exists_target hX hfull h5 hF hP.1 hP.2.1
  obtain ⟨G', hG', hP'G', hG'F⟩ := exists_target hX hfull h5 hF hP'.1 hP'.2.1
  have hs : ∀ x, P ∈ signedRidges F x ↔ x ∈ (G : Set E) := fun x ↦
    ⟨fun h ↦ (exists_target_mem_iff hX hfull h5 hF hP.1 hP.2.1 hG hPG hGF).1 h.2.2.2,
      fun h ↦ ⟨hP.1, hP.2.1, hP.2.2,
        (exists_target_mem_iff hX hfull h5 hF hP.1 hP.2.1 hG hPG hGF).2 h⟩⟩
  have hs' : ∀ x, P' ∈ signedRidges F x ↔ x ∈ (G' : Set E) := fun x ↦
    ⟨fun h ↦ (exists_target_mem_iff hX hfull h5 hF hP'.1 hP'.2.1 hG' hP'G' hG'F).1 h.2.2.2,
      fun h ↦ ⟨hP'.1, hP'.2.1, hP'.2.2,
        (exists_target_mem_iff hX hfull h5 hF hP'.1 hP'.2.1 hG' hP'G' hG'F).2 h⟩⟩
  rw [← hPP'C, CentralAt.facetMult_inter_eq_three_iff hX hfull hc h5 h18 hF hA hw hwF hwF' hP.1
    hP'.1 hP.2.2 hP'.2.2 hPP' hP.2.1 hP'.2.1 hG hG' hPG hP'G' hGF hG'F, h, insert_subset_iff,
    singleton_subset_iff, insert_subset_iff, singleton_subset_iff, hs, hs, hs', hs']
  constructor
  · rintro ⟨x, ⟨rfl | rfl, hxG⟩, hxG'⟩
    exacts [Or.inl ⟨hxG, hxG'⟩, Or.inr ⟨hxG, hxG'⟩]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [⟨w, ⟨mem_insert _ _, h₁⟩, h₂⟩, ⟨-w, ⟨mem_insert_of_mem _ rfl, h₁⟩, h₂⟩]

/-- **Source signs (b)**, set form: the squares of `F` with triangular links correspond to
the two-element sets of prism ridges of sign `+` and those of sign `-`. -/
private theorem ncard_triangularSquares (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {w : E} (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) :
    (triangularSquares F).ncard = {t | t ⊆ signedRidges F w ∧ t.ncard = 2}.ncard +
      {t | t ⊆ signedRidges F (-w) ∧ t.ncard = 2}.ncard := by
  have := hX.finite_face
  have hb := bijOn_ridgesThrough hX hF hA
  have hTS : triangularSquares F ⊆ squares F := fun C hC ↦ ⟨hC.1, hC.2.1, hC.2.2.1⟩
  have hiff := fun {C : Face X} (hC : C ∈ squares F) ↦
    facetMult_eq_three_iff_subset hX hfull hc h5 h18 hF hA hw hwF hwF' hC
  have himg : ridgesThrough F '' triangularSquares F =
      {t | t ⊆ signedRidges F w ∧ t.ncard = 2} ∪ {t | t ⊆ signedRidges F (-w) ∧ t.ncard = 2} := by
    ext t
    constructor
    · rintro ⟨C, hC, rfl⟩
      have h2 := (hb.mapsTo (hTS hC)).2
      rcases (hiff (hTS hC)).1 hC.2.2.2 with h | h
      exacts [Or.inl ⟨h, h2⟩, Or.inr ⟨h, h2⟩]
    · intro ht
      have hQ : t ∈ {t | t ⊆ prismRidges F ∧ t.ncard = 2} := by
        rcases ht with ⟨ht, h2⟩ | ⟨ht, h2⟩
        exacts [⟨ht.trans (signedRidges_subset F _), h2⟩, ⟨ht.trans (signedRidges_subset F _), h2⟩]
      obtain ⟨C, hC, rfl⟩ := hb.surjOn hQ
      exact ⟨C, ⟨hC.1, hC.2.1, hC.2.2, (hiff hC).2 (ht.imp And.left And.left)⟩, rfl⟩
  have hd : Disjoint {t | t ⊆ signedRidges F w ∧ t.ncard = 2}
      {t | t ⊆ signedRidges F (-w) ∧ t.ncard = 2} := by
    refine disjoint_left.2 fun t ⟨h₁, h₂⟩ ⟨h₁', _⟩ ↦ ?_
    obtain ⟨R, hR⟩ := nonempty_of_ncard_ne_zero (by omega : t.ncard ≠ 0)
    exact disjoint_left.1 (disjoint_signedRidges hX hfull hc h5 hF w) (h₁ hR) (h₁' hR)
  rw [← (hb.injOn.mono hTS).ncard_image, himg, ncard_union_eq hd]

/-- The values of `C(a, 2) + C(b, 2)` for `a + b ≤ 4`, and the cases where it is `3`. -/
private theorem choose_two_add_choose_two {a b : ℕ} (h : a + b ≤ 4) :
    a.choose 2 + b.choose 2 ∈ ({0, 1, 2, 3, 6} : Finset ℕ) ∧
      (a.choose 2 + b.choose 2 = 3 → (a = 3 ∧ b ≤ 1) ∨ (b = 3 ∧ a ≤ 1)) := by
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> revert h <;> decide

/-- If three prism ridges of a source have sign `+` and at most one has sign `-`, the squares with
triangular links are exactly those not contained in the fourth prism ridge `R₀`. -/
private theorem exists_ridge_of_ncard_eq_three (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {w : E} (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    (h3 : (signedRidges F w).ncard = 3) (h1 : (signedRidges F (-w)).ncard ≤ 1) :
    ∃ R₀ : Face X, R₀.rank = 4 ∧ R₀ ≤ F ∧ (extremePoints ℝ (R₀ : Set E)).ncard = 6 ∧
      ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ F →
        (facetMult X (C : Set E) = 3 ↔ ¬ C ≤ R₀) := by
  have := hX.finite_face
  have hsub := signedRidges_subset F w
  have hd : (prismRidges F \ signedRidges F w).ncard = 1 := by
    have := ncard_sdiff_add_ncard_of_subset hsub (toFinite _)
    rw [ncard_prismRidges hX hA, h3] at this
    omega
  obtain ⟨R₀, hR₀⟩ := ncard_eq_one.1 hd
  have hR₀Q : R₀ ∈ prismRidges F \ signedRidges F w := hR₀ ▸ mem_singleton R₀
  -- a prism ridge has sign `+` iff it is not `R₀`
  have hsign : ∀ R ∈ prismRidges F, R ∈ signedRidges F w ↔ R₀ ≠ R := by
    refine fun R hR ↦ ⟨fun h h' ↦ hR₀Q.2 (h' ▸ h), fun h ↦ by_contra fun h' ↦ h ?_⟩
    have : R ∈ prismRidges F \ signedRidges F w := ⟨hR, h'⟩
    rw [hR₀] at this
    exact this.symm
  refine ⟨R₀, hR₀Q.1.1, hR₀Q.1.2.1, hR₀Q.1.2.2, fun C hC hC4 hCF ↦ ?_⟩
  have hCs : C ∈ squares F := ⟨hC, hCF, hC4⟩
  obtain ⟨P, P', hPP', h, -⟩ := ridgesThrough_eq_pair hX hF hA hCs
  have hP : P ∈ prismRidges F := (show P ∈ ridgesThrough F C by rw [h]; exact mem_insert _ _).1
  have hP' : P' ∈ prismRidges F :=
    (show P' ∈ ridgesThrough F C by rw [h]; exact mem_insert_of_mem _ rfl).1
  -- `C ≤ R₀` iff `R₀` is one of the two prism ridges through `C`
  have hCR₀ : C ≤ R₀ ↔ R₀ = P ∨ R₀ = P' := by
    change _ ↔ R₀ ∈ ({P, P'} : Set (Face X))
    rw [← h]
    exact ⟨fun h' ↦ ⟨hR₀Q.1, h'⟩, fun h' ↦ h'.2⟩
  -- the sign `-` occurs at most once
  have hneg : ¬ (P ∈ signedRidges F (-w) ∧ P' ∈ signedRidges F (-w)) := fun ⟨h₁, h₂⟩ ↦ by
    have := ncard_le_ncard (insert_subset h₁ (singleton_subset_iff.2 h₂)) (toFinite _)
    rw [ncard_pair hPP'] at this
    omega
  rw [facetMult_eq_three_iff_subset hX hfull hc h5 h18 hF hA hw hwF hwF' hCs, h, hCR₀,
    insert_subset_iff, singleton_subset_iff, insert_subset_iff, singleton_subset_iff, hsign P hP,
    hsign P' hP']
  tauto

/-! ### The six squares of a facet of type `A` -/

/-- **Product type faces (b)**, counted in `X`: a face `F` of type `A = Δ₃ × Δ₁` of a polytope
`X` contains exactly six squares of `X` (faces of rank `3` with four vertices). -/
theorem PolytopeSet.natCard_squares_of_typeA (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4} = 6 := by
  refine (Nat.card_coe_set_eq (squares F)).trans ?_
  have h : squares F =
      {C : Face X | C ≤ F ∧ (C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4)} :=
    Set.ext fun _ ↦ ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c⟩, fun ⟨b, a, c⟩ ↦ ⟨a, b, c⟩⟩
  rw [h, ncard_le_and]
  exact (CombEquiv.typeA_faces (F.isFaceOf.polytopeSet hX) hA).2.2.1.2

namespace CentralAt

/-! ### Source signs (b) -/

/-- **Source signs (b)**: the number `T` of squares of the source `F` with triangular links is
`C(n₊, 2) + C(n₋, 2)`, and `n₊ + n₋ ≤ 4`. The squares of `F` correspond to the pairs of its four
prism ridges (source labels (a)), and a square has a triangular link iff its two prism ridges
have the same nonzero sign (`CentralAt.facetMult_inter_eq_three_iff`); no prism ridge has both
signs. -/
theorem natCard_triangularSquares (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) :
    Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) = 3} =
      (sourceSignCount F w).choose 2 + (sourceSignCount F (-w)).choose 2 ∧
    sourceSignCount F w + sourceSignCount F (-w) ≤ 4 := by
  have := hX.finite_face
  rw [sourceSignCount_eq, sourceSignCount_eq]
  refine ⟨?_, ?_⟩
  · rw [← ncard_powerset_ncard (toFinite _), ← ncard_powerset_ncard (toFinite _)]
    exact (Nat.card_coe_set_eq (triangularSquares F)).trans
      (ncard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF')
  · rw [← ncard_union_eq (disjoint_signedRidges hX hfull hc h5 hF w), ← ncard_prismRidges hX hA]
    exact ncard_le_ncard (union_subset (signedRidges_subset F _) (signedRidges_subset F _))

/-- **Source signs (b)**: `T ∈ {0, 1, 2, 3, 6}`, from `T = C(n₊, 2) + C(n₋, 2)` and
`n₊ + n₋ ≤ 4`. -/
theorem natCard_triangularSquares_mem (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {w : E} (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) :
    Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) = 3} ∈ ({0, 1, 2, 3, 6} : Finset ℕ) := by
  obtain ⟨hT, hle⟩ := natCard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF'
  rw [hT]
  exact (choose_two_add_choose_two hle).1

/-- **Source signs (b)**: if `T = 3`, there is a prism ridge `R₀` of the source `F` such that
the squares of `F` with triangular links are exactly those not contained in `R₀`. Then one sign
occurs at three prism ridges and the other at most once, and `R₀` is the fourth. The omitted pair is
obtained inside (`CentralAt.exists_omittedPair_of_source`); the hypothesis `h3` is a case of the
actual count. -/
theorem exists_ridge_of_natCard_triangularSquares_eq_three (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (h3 : Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) = 3} = 3) :
    ∃ R₀ : Face X, R₀.rank = 4 ∧ R₀ ≤ F ∧ (extremePoints ℝ (R₀ : Set E)).ncard = 6 ∧
      ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ F →
        (facetMult X (C : Set E) = 3 ↔ ¬ C ≤ R₀) := by
  obtain ⟨-, w, hw, hwF, hwF', -⟩ := exists_omittedPair_of_source hX hc h18 hA
  obtain ⟨hT, hle⟩ := natCard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF'
  rw [sourceSignCount_eq, sourceSignCount_eq] at hT hle
  rcases (choose_two_add_choose_two hle).2 (hT.symm.trans h3) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact exists_ridge_of_ncard_eq_three hX hfull hc h5 h18 hF hA hw hwF hwF' ha hb
  · have hw' : -w ∈ extremePoints ℝ X := by
      rw [← hc.neg_extremePoints]
      simpa using hw
    refine exists_ridge_of_ncard_eq_three hX hfull hc h5 h18 hF hA hw' hwF' (by rwa [neg_neg]) ha
      ?_
    rwa [neg_neg]

end CentralAt

end KalaiD5
