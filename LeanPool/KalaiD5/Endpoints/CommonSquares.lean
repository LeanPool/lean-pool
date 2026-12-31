/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceSquares
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges
public import LeanPool.KalaiD5.Recognition.TenPairs

/-!
# Complementary common squares of two sources

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X`
is a full-dimensional five-polytope centred at `0` and centrally symmetric; a *source* is a facet of
type `A`, and a *square* is a face of rank `3` with four vertices.

* `IsPrismAdjacent π π'`: two distinct facet pairs with representatives `F, G` such that `F ∩ G`
  is a ridge with six vertices; `commonSquares π π'`: the square orbits contained in both pairs.
* (a) `CentralAt.ncard_commonSquares_of_isPrismAdjacent`: prism-adjacent source pairs share three
  square orbits.
* (b) `CentralAt.seven_le_ncard_inter_add_ncard_inter_neg`: for sources `F, G` and `f₀ X = 18`,
  `f₀ (F ∩ G) + f₀ (F ∩ -G) ≥ 7`.
* (c) `CentralAt.inter_eq_square_of_not_prism` (face level) and
  `CentralAt.ncard_commonSquares_of_not_isPrismAdjacent`: otherwise they share `0` or `2`.

The common orbits of `{F, -F}` and `{G, -G}` are the orbits of the squares of `F` contained in
`F ∩ G` or `F ∩ -G` (`squaresIn F G` below, counted through `ncard_commonSquares_mk`).
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Definitions -/

/-- The facet pairs `π, π'` are *prism-adjacent*: they are distinct and
have representatives `F, G` whose intersection is a ridge `R` (a face of rank `4`) with six
vertices. The existential over representatives covers `F ∩ -G` as well. This is the edge relation
of the graph `Γ(𝒜)` of the source ledger. -/
def IsPrismAdjacent (π π' : AntipodalPairs X 5) : Prop :=
  π ≠ π' ∧ ∃ F G : {F : Face X // F.rank = 5}, Quotient.mk _ F = π ∧ Quotient.mk _ G = π' ∧
    ∃ R : Face X, R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧
      (R : Set E) = (F.val : Set E) ∩ G.val

/-- The square orbits `σ` contained in both facet pairs `π` and `π'`
(`SquareIn`). -/
def commonSquares (π π' : AntipodalPairs X 5) : Set (AntipodalPairs X 3) :=
  {σ | SquareIn σ π ∧ SquareIn σ π'}

/-! ### Private helpers -/

/-- The antipodal face `-G` of a face `G` of a set centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a face of rank `k`, as a member of `{G : Face X // G.rank = k}`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨negFace hc G.val, (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    (Quotient.mk (antipodalSetoid X k) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- The vertices of a face `K ≤ H` are vertices of `H`. -/
private theorem extremePoints_subset_of_le {K H : Face X} (hKH : K ≤ H) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (H : Set E) := fun x hx ↦ by
  have hx' := Set.ext_iff.1 K.isFaceOf.extremePoints_eq x |>.1 hx
  exact Set.ext_iff.1 H.isFaceOf.extremePoints_eq x |>.2 ⟨hKH hx'.1, hx'.2⟩

/-- A face of type `A` has eight vertices. -/
private theorem ncard_extremePoints_eq_eight (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    (extremePoints ℝ (F : Set E)).ncard = 8 := by
  exact (F.isFaceOf.polytopeSet hX).natCard_rank_eq_one.symm.trans
    (CombEquiv.typeA_faces (F.isFaceOf.polytopeSet hX) hA).1.1

/-- The squares `C` of `X` with `C ≤ F` and `C ⊆ G` or `C ⊆ -G`. -/
private def squaresIn (F G : Face X) : Set {C : Face X // C.rank = 3} :=
  {C | (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧ C.val ≤ F ∧
    ((C.val : Set E) ⊆ G ∨ (C.val : Set E) ⊆ -(G : Set E))}

private theorem squaresIn_negFace (hc : CentralAt 0 X) (F G : Face X) :
    squaresIn F (negFace hc G) = squaresIn F G := by
  ext C
  change _ ∧ _ ∧ (_ ⊆ -(G : Set E) ∨ _ ⊆ -(-(G : Set E))) ↔ _
  rw [neg_neg, or_comm]
  rfl

/-- A square orbit contained in the pair `{H, -H}` has a lift contained in `H`. -/
private theorem exists_lift (hc : CentralAt 0 X) {σ : AntipodalPairs X 3}
    {H : {F : Face X // F.rank = 5}} (h : SquareIn σ (Quotient.mk _ H)) :
    ∃ D : {C : Face X // C.rank = 3}, Quotient.mk _ D = σ ∧
      (extremePoints ℝ (D.val : Set E)).ncard = 4 ∧ D.val ≤ H.val := by
  obtain ⟨C, F, rfl, hF, h4, hle⟩ := h
  rcases coe_eq_or_eq_neg hF with h | h
  · refine ⟨C, rfl, h4, fun x hx ↦ ?_⟩
    change x ∈ (H.val : Set E)
    rw [← h]
    exact hle hx
  · refine ⟨negRk hc C, mk_negRk hc C, ?_, fun x hx ↦ ?_⟩
    · change (extremePoints ℝ (-(C.val : Set E))).ncard = 4
      rw [extremePoints_neg, Set.ncard_neg, h4]
    · have : -x ∈ (F.val : Set E) := hle (show -x ∈ (C.val : Set E) from hx)
      rw [h] at this
      simpa using this

/-- The common square orbits of `{F, -F}` and `{G, -G}` are the orbits of `squaresIn F G`, and
distinct members of `squaresIn F G` have distinct orbits (`F ∩ -F = ∅`); so they are
equinumerous. -/
private theorem ncard_commonSquares_mk (hc : CentralAt 0 X) {F G : {F : Face X // F.rank = 5}}
    (hFX : (F.val : Set E) ≠ X) :
    (commonSquares (Quotient.mk _ F) (Quotient.mk _ G)).ncard = (squaresIn F.val G.val).ncard := by
  have himage : commonSquares (Quotient.mk _ F) (Quotient.mk _ G) =
      Quotient.mk (antipodalSetoid X 3) '' squaresIn F.val G.val := by
    ext σ
    refine ⟨fun ⟨hσF, hσG⟩ ↦ ?_, ?_⟩
    · obtain ⟨D, rfl, hD4, hDF⟩ := exists_lift hc hσF
      obtain ⟨D', hD', -, hD'G⟩ := exists_lift hc hσG
      refine ⟨D, ⟨hD4, hDF, ?_⟩, rfl⟩
      rcases coe_eq_or_eq_neg hD'.symm with h | h
      · exact Or.inl (h ▸ hD'G)
      · exact Or.inr (h ▸ Set.neg_subset_neg.2 hD'G)
    · rintro ⟨C, ⟨h4, hCF, hCG | hCG⟩, rfl⟩
      · exact ⟨⟨C, F, rfl, rfl, h4, hCF⟩, ⟨C, G, rfl, rfl, h4, hCG⟩⟩
      · exact ⟨⟨C, F, rfl, rfl, h4, hCF⟩, ⟨C, negRk hc G, rfl, mk_negRk hc G, h4, hCG⟩⟩
  rw [himage]
  refine Set.InjOn.ncard_image fun C hC C' hC' h ↦ ?_
  rcases coe_eq_or_eq_neg h with h | h
  · exact Subtype.ext (SetLike.coe_injective h)
  · exfalso
    obtain ⟨x, hx⟩ := C.val.nonempty_of_rank_eq_add_one C.property
    have hx' : x ∈ (F.val : Set E) ∩ -(F.val : Set E) :=
      ⟨hC.2.1 hx, hC'.2.1 (show -x ∈ (C'.val : Set E) by rw [← neg_neg (C'.val : Set E),
                                                           ← h]; simpa)⟩
    exact (hc.inter_neg_eq_empty F.val.isFaceOf hFX).subset hx'

namespace CentralAt

/-! ### (a): prism-adjacent pairs -/

/-- If `F ∩ G` is a ridge `R` with six vertices of the source `F`, then `squaresIn F G` consists of
the three squares of `F` in `R`: a square in `F ∩ -G` would have four vertices in `F` off the six
of `R`, but `F` has only eight. -/
private theorem ncard_squaresIn_of_prism (hX : PolytopeSet X) (hc : CentralAt 0 X) {F G R : Face X}
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hGX : (G : Set E) ≠ X)
    (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hRFG : (R : Set E) = (F : Set E) ∩ G) : (squaresIn F G).ncard = 3 := by
  have hmem : ∀ {x}, x ∈ (R : Set E) ↔ x ∈ (F : Set E) ∩ G := fun {x} ↦ by rw [hRFG]
  have hRF : R ≤ F := fun x hx ↦ (hmem.1 hx).1
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hS : squaresIn F G = {C | (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧ C.val ≤ R} := by
    ext C
    refine ⟨?_, fun ⟨h4, hCR⟩ ↦ ⟨h4, hCR.trans hRF, Or.inl fun x hx ↦ (hmem.1 (hCR hx)).2⟩⟩
    rintro ⟨h4, hCF, hCG | hCG⟩
    · exact ⟨h4, fun x hx ↦ hmem.2 ⟨hCF hx, hCG hx⟩⟩
    · exfalso
      have hdisj : Disjoint (extremePoints ℝ (C.val : Set E)) (extremePoints ℝ (R : Set E)) := by
        refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
        have : x ∈ (G : Set E) ∩ -(G : Set E) :=
          ⟨(hmem.1 (extremePoints_subset hx')).2, hCG (extremePoints_subset hx)⟩
        exact (hc.inter_neg_eq_empty G.isFaceOf hGX).subset this
      have hU := ncard_le_ncard (union_subset (extremePoints_subset_of_le hCF)
        (extremePoints_subset_of_le hRF)) (hfin F)
      rw [ncard_union_eq hdisj (hfin C.val) (hfin R), h4, hR6,
        ncard_extremePoints_eq_eight hX hFA] at hU
      omega
  -- the squares of `F` in `R`, as faces of the polytope `F` (type-`A` ridges)
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq F R hRF
  have h3 := (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hFA).2.2.2 R' hR hR6
  rw [hS, ← Nat.card_coe_set_eq]
  refine Eq.trans (Nat.card_congr (Equiv.ofBijective
    (fun C ↦ ⟨⟨F.ofFace C.val, C.property.2.1⟩, C.property.2.2, C.property.1⟩) ⟨fun C C' h ↦ ?_,
        ?_⟩)).symm h3
  · exact Subtype.ext (Face.ofFace_injective F (congrArg (·.val.val) h))
  · rintro ⟨C, h4, hCR⟩
    obtain ⟨C', hC'⟩ := Face.exists_ofFace_eq F C.val (hCR.trans hRF)
    refine ⟨⟨C', fun x hx ↦ hCR (hC' ▸ hx), by rw [← Face.rank_ofFace, hC', C.property],
      by rw [← Face.coe_ofFace, hC', h4]⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hC')

/-- **Common squares (a)**: prism-adjacent source pairs share exactly three square orbits.
With representatives `F, G` such that `F ∩ G` is a ridge with six vertices, the common orbits are
those of the three squares of `F` in that ridge (type-`A` ridges). Only the first pair needs
to be a source; `f₀ X = 18` is not used. -/
theorem ncard_commonSquares_of_isPrismAdjacent (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {π π' : AntipodalPairs X 5}
    (hπ : IsSourcePair π) (h : IsPrismAdjacent π π') : (commonSquares π π').ncard = 3 := by
  obtain ⟨-, F, G, rfl, rfl, R, hR, hR6, hRFG⟩ := h
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  rw [ncard_commonSquares_mk hc (F.val.coe_ne_of_rank_eq_finrank (F.property.trans hd.symm)
      (by omega))]
  exact ncard_squaresIn_of_prism hX hc ((isSourcePair_mk_iff F).1 hπ)
    (G.val.coe_ne_of_rank_eq_finrank (G.property.trans hd.symm) (by omega)) hR hR6 hRFG

/-! ### (b): the overlap of the supports -/

/-- **Common squares (b)**: for two sources `F, G` of `X` with `f₀ X = 18`,
`f₀ (F ∩ G) + f₀ (F ∩ -G) ≥ 7`: with nine antipodal representatives, both sources have eight
labels and the left side is the number of common labels (signed intersections). No
hypothesis `G ≠ ±F` is needed: for `G = F` the left side is `8`. -/
theorem seven_le_ncard_inter_add_ncard_inter_neg (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F G : Face X} (hF : F.rank = 5) (hG : G.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    7 ≤ (extremePoints ℝ ((F : Set E) ∩ G)).ncard +
      (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard := by
  obtain ⟨v, hv⟩ := hc.exists_isAntipodalReps_fin hX (n := 9) (by omega)
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have := hv.ncard_inter_add_ncard_inter_neg hc
    (F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega))
    (G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega))
  rw [ncard_extremePoints_eq_eight hX hFA, ncard_extremePoints_eq_eight hX hGA,
    Fintype.card_fin] at this
  omega

/-! ### (c): pairs that are not prism-adjacent -/

/-- **Common squares (c)**, face level: let `F, G` be sources with `G ≠ F`, `f₀ X = 18`, and
neither `F ∩ G` nor `F ∩ -G` a ridge with six vertices. If a square `C` lies in `F` and `G`, then
`F ∩ G = C` and `F ∩ -G` is a square `C'`. `F ∩ G` is a face of `F` strictly between `C` and `F`
or equal to `C`; a ridge of `F` through `C` has six vertices (type-`A` ridges), which is
excluded, so `F ∩ G = C`. By (b), `F ∩ -G` has at least three vertices, and it is disjoint from
`C`, so it is a square (product-type faces, last clause).

The hypothesis `(G : Set E) ≠ -(F : Set E)` is not needed: it follows from `C ≤ F`, `C ≤ G`,
`C ≠ ∅` and `F ∩ -F = ∅`, and the proof does not use it. Only the first clause of `hnot` is used. -/
theorem inter_eq_square_of_not_prism (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F G C : Face X}
    (hF : F.rank = 5) (hG : G.rank = 5)
    (hFA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hGA : CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hGF : G ≠ F)
    (hnot : ∀ R : Face X, R.rank = 4 → (extremePoints ℝ (R : Set E)).ncard = 6 →
      (R : Set E) ≠ (F : Set E) ∩ G ∧ (R : Set E) ≠ (F : Set E) ∩ -(G : Set E))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hCG : C ≤ G) :
    (F : Set E) ∩ G = C ∧ ∃ C' : Face X, C'.rank = 3 ∧
      (extremePoints ℝ (C' : Set E)).ncard = 4 ∧ (C' : Set E) = (F : Set E) ∩ -(G : Set E) := by
  have hpF : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  let I₁ : Face X := ⟨(F : Set E) ∩ G, F.isFaceOf.inter G.isFaceOf⟩
  let I₂ : Face X := ⟨(F : Set E) ∩ -(G : Set E), hc.isFaceOf_inter_neg F G⟩
  have hCI : C ≤ I₁ := fun x hx ↦ ⟨hCF hx, hCG hx⟩
  have hIF : I₁ ≤ F := inter_subset_left
  -- `I₁ ≠ F`, since `F ⊆ G` would give `F = G`
  have hIF' : I₁ < F := lt_of_le_of_ne hIF fun h ↦ hGF
    (eq_of_le_of_rank_eq hX (fun x hx ↦ (show x ∈ (I₁ : Set E) from h ▸ hx).2)
      (hF.trans hG.symm)).symm
  have hr := Face.rank_strictMono hX hIF'
  have hr' := (Face.rank_strictMono hX).monotone hCI
  -- `I₁` is not a ridge: a ridge of `F` through `C` has six vertices
  have hI₁ : (F : Set E) ∩ G = C := by
    by_contra hne
    have hlt : C < I₁ := lt_of_le_of_ne hCI fun h ↦ hne (congrArg SetLike.coe h).symm
    have := Face.rank_strictMono hX hlt
    obtain ⟨C', rfl⟩ := Face.exists_ofFace_eq F C hCF
    obtain ⟨I', hI'⟩ := Face.exists_ofFace_eq F I₁ hIF
    have h6 := (CombEquiv.typeA_ridges hpF hFA).2.2.1 C' I' hC hC4
      (fun x hx ↦ by have := hCI hx; rwa [← hI'] at this)
      (by rw [← Face.rank_ofFace, hI']; omega)
    rw [← Face.coe_ofFace, hI'] at h6
    exact (hnot I₁ (by omega) h6).1 rfl
  refine ⟨hI₁, ?_⟩
  -- `I₂` has at least three vertices and is disjoint from the square `C`
  have h7 := seven_le_ncard_inter_add_ncard_inter_neg hX hfull hc h5 h18 hF hG hFA hGA
  rw [hI₁, hC4] at h7
  have hdisj : Disjoint (C : Set E) (I₂ : Set E) := by
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
    rw [← hI₁]
    exact hc.disjoint_inter_inter_neg F
      (G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega))
  obtain ⟨K, rfl⟩ := Face.exists_ofFace_eq F C hCF
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F I₂ inter_subset_left
  have hK'd : Disjoint ((F.ofFace K : Face X) : Set E) ((F.ofFace K' : Face X) : Set E) := by
    rw [hK']
    exact hdisj
  have hK'3 : 3 ≤ (extremePoints ℝ ((F.ofFace K' : Face X) : Set E)).ncard := by
    rw [hK']
    change 3 ≤ (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard
    omega
  have hsq := (CombEquiv.typeA_faces hpF hFA).2.2.2.2 K K' hC hC4 hK'd hK'3
  rw [← Face.rank_ofFace, ← Face.coe_ofFace, hK'] at hsq
  exact ⟨I₂, hsq.1, hsq.2, rfl⟩

/-- With the conclusion of `inter_eq_square_of_not_prism`, `squaresIn F G = {C, C'}`, two distinct
squares. -/
private theorem ncard_squaresIn_eq_two (hX : PolytopeSet X) (hc : CentralAt 0 X)
    {F G : Face X} (hGX : (G : Set E) ≠ X) {C C' : {C : Face X // C.rank = 3}}
    (hC4 : (extremePoints ℝ (C.val : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C'.val : Set E)).ncard = 4) (hI₁ : (F : Set E) ∩ G = C.val)
    (hI₂ : (C'.val : Set E) = (F : Set E) ∩ -(G : Set E)) : (squaresIn F G).ncard = 2 := by
  have h₁ : ∀ {x}, x ∈ (C.val : Set E) ↔ x ∈ (F : Set E) ∩ G := fun {x} ↦ by rw [hI₁]
  have h₂ : ∀ {x}, x ∈ (C'.val : Set E) ↔ x ∈ (F : Set E) ∩ -(G : Set E) := fun {x} ↦ by rw [hI₂]
  have hS : squaresIn F G = {C, C'} := by
    ext D
    simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨-, hDF, hDG | hDG⟩
      · exact Or.inl (Subtype.ext (eq_of_le_of_rank_eq hX (fun x hx ↦ h₁.2 ⟨hDF hx, hDG hx⟩)
          (D.property.trans C.property.symm)))
      · exact Or.inr (Subtype.ext (eq_of_le_of_rank_eq hX (fun x hx ↦ h₂.2 ⟨hDF hx, hDG hx⟩)
          (D.property.trans C'.property.symm)))
    · rintro (rfl | rfl)
      · exact ⟨hC4, fun x hx ↦ (h₁.1 hx).1, Or.inl fun x hx ↦ (h₁.1 hx).2⟩
      · exact ⟨hC'4, fun x hx ↦ (h₂.1 hx).1, Or.inr fun x hx ↦ (h₂.1 hx).2⟩
  rw [hS, ncard_pair]
  rintro rfl
  obtain ⟨x, hx⟩ := C.val.nonempty_of_rank_eq_add_one C.property
  exact Set.disjoint_left.1 (hc.disjoint_inter_inter_neg F hGX) (h₁.1 hx) (h₂.1 hx)

/-- **Common squares (c)**: two distinct source pairs that are not prism-adjacent share `0` or
`2` square orbits, when `f₀ X = 18`. With representatives `F, G`, if some square of `F` lies in
`F ∩ G` (otherwise replace `G` by `-G`), then `F ∩ G = C` and `F ∩ -G = C'` are squares
(`inter_eq_square_of_not_prism`), and the common orbits are those of `C` and `C'`. -/
theorem ncard_commonSquares_of_not_isPrismAdjacent (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π') (hne : π ≠ π')
    (h : ¬ IsPrismAdjacent π π') :
    (commonSquares π π').ncard = 0 ∨ (commonSquares π π').ncard = 2 := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep π
  obtain ⟨G, rfl⟩ := Quotient.exists_rep π'
  have hFA := (isSourcePair_mk_iff F).1 hπ
  have hGA := (isSourcePair_mk_iff G).1 hπ'
  have hnGA := (isSourcePair_mk_iff (negRk hc G)).1 (by rwa [mk_negRk])
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hGX := G.val.coe_ne_of_rank_eq_finrank (G.property.trans hd.symm) (by omega)
  rw [ncard_commonSquares_mk hc (F.val.coe_ne_of_rank_eq_finrank (F.property.trans hd.symm)
      (by omega))]
  rcases (squaresIn F.val G.val).eq_empty_or_nonempty with hS | ⟨C, h4, hCF, hCG | hCG⟩
  · exact Or.inl (by rw [hS, ncard_empty])
  · -- a common square in `F ∩ G`
    obtain ⟨hI₁, C', hC', hC'4,
        hI₂⟩ := inter_eq_square_of_not_prism hX hfull hc h5 h18 F.property G.property
      hFA hGA (fun e ↦ hne (Quotient.sound (Or.inl (congrArg SetLike.coe e))))
      (fun R hR hR6 ↦ ⟨fun e ↦ h ⟨hne, F, G, rfl, rfl, R, hR, hR6, e⟩,
        fun e ↦ h ⟨hne, F, negRk hc G, rfl, mk_negRk hc G, R, hR, hR6, e⟩⟩) C.property h4 hCF hCG
    exact Or.inr (ncard_squaresIn_eq_two hX hc hGX (C' := ⟨C', hC'⟩) h4 hC'4 hI₁ hI₂)
  · -- a common square in `F ∩ -G`: replace `G` by `-G`
    have hnGX := (negRk hc G).val.coe_ne_of_rank_eq_finrank ((negRk hc G).property.trans hd.symm)
      (by omega)
    obtain ⟨hI₁, C', hC', hC'4, hI₂⟩ := inter_eq_square_of_not_prism hX hfull hc h5 h18 F.property
      (negRk hc G).property hFA hnGA
      (fun e ↦ hne (Quotient.sound (Or.inr (by
        change (G.val : Set E) = -(F.val : Set E)
        rw [← congrArg SetLike.coe e]
        exact (neg_neg _).symm))))
      (fun R hR hR6 ↦ ⟨fun e ↦ h ⟨hne, F, negRk hc G, rfl, mk_negRk hc G, R, hR, hR6, e⟩,
        fun e ↦ h ⟨hne, F, G, rfl, rfl, R, hR, hR6, e.trans (by
          change (F.val : Set E) ∩ -(-(G.val : Set E)) = _
          rw [neg_neg])⟩⟩) C.property h4 hCF hCG
    rw [← squaresIn_negFace hc]
    exact Or.inr (ncard_squaresIn_eq_two hX hc hnGX (C' := ⟨C', hC'⟩) h4 hC'4 hI₁ hI₂)

end CentralAt

end KalaiD5
