/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ProductSquares
public import LeanPool.KalaiD5.Endpoints.SourceSquares

/-!
# The `D`-square payment

Let `X` be a full-dimensional polytope in a five-dimensional space, centred at `0` and centrally
symmetric, with at most `20` vertices. A *`D` node* is an antipodal facet pair `{F, -F}` whose
facets have type `D = Δ₂ × Δ₂` (`IsTypeDPair`); an *`A` node* is a source pair (`IsSourcePair`,
type `A = Δ₃ × Δ₁`). A *square* is a face of rank `3` with four vertices; it is *triangular* if it
lies in exactly three facets. `t(F)` is `simpleRidgeCount F` and `V` is `polygonDefect X`.

* `isTypeDPair_mk_iff`: `{F, -F}` is a `D` node iff `F` has type `D`.
* (a) `CentralAt.exists_ridge_eq_inter_of_combEquiv_D_of_square`: two facets `F ≠ G` of type `D`
  through a common square meet in a ridge.
* (b) `CentralAt.natCard_typeD_facets_le_two`: a nontriangular square lies in at most two facets of
  type `D`.
* (c) `CentralAt.sum_simpleRidgeCount_div_two_le_polygonDefect`: `∑_{π ∈ 𝒟} ⌈t_π / 2⌉ ≤ V` for a
  set `𝒟` of `D` nodes, `t_π` read at the chosen representative `Quotient.out π`.
* (d) `CentralAt.ncard_typeD_mul_le_polygonDefect`: `d ⌈(d - 1 + A) / 2⌉ ≤ V`.
* (e) `CentralAt.three_mul_ncard_typeD_le_polygonDefect`: if every facet is simple, `3 d ≤ V`.

Each theorem's docstring sketches its proof. No hypothesis supplies
a count, an incidence or the conclusion; all counts are read in `ℤ`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### `D` nodes -/

/-- **D square payment**: the antipodal facet pair `π` is a *`D` node*: it has a facet of
type `D = Δ₂ × Δ₂`. Both facets of `π` then have type `D` (`isTypeDPair_mk_iff`). -/
def IsTypeDPair (π : AntipodalPairs X 5) : Prop :=
  ∃ F : {F : Face X // F.rank = 5}, Quotient.mk _ F = π ∧
    CombEquiv (F.val : Set E) (simplexModel 2 ×ˢ simplexModel 2)

/-- **D square payment**: the pair `{F, -F}` is a `D` node iff `F` has type `D`: negation is
an injective linear map, so `-F` has the type of `F`. As for `CentralAt.isSourcePair_mk_iff`, no
centring hypothesis is needed. -/
theorem isTypeDPair_mk_iff (F : {F : Face X // F.rank = 5}) :
    IsTypeDPair (Quotient.mk _ F) ↔
      CombEquiv (F.val : Set E) (simplexModel 2 ×ˢ simplexModel 2) := by
  refine ⟨fun ⟨G, hG, hD⟩ ↦ ?_, fun hD ↦ ⟨F, rfl, hD⟩⟩
  rcases (Quotient.exact hG : (F.val : Set E) = G.val ∨ (F.val : Set E) =
      -(G.val : Set E)) with h | h
  · rwa [h]
  · rw [h]
    exact combEquiv_neg hD

namespace CentralAt

/-! ### Private helpers -/

/-- The antipode `-G` of a face of rank `k` of a set centred at `0`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    (Quotient.mk (antipodalSetoid X k) (negRk hc G)) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- The chosen representative of an antipodal pair lies in it. -/
private theorem mk_out {k : ℕ} (π : AntipodalPairs X k) :
    (Quotient.mk (antipodalSetoid X k) (Quotient.out π) : AntipodalPairs X k) = π :=
  Quotient.out_eq π

/-- The antipodal pairs of faces of rank `k` of a polytope are finitely many. -/
private theorem finite_antipodalPairs (hX : PolytopeSet X) (k : ℕ) :
    Finite (AntipodalPairs X k) := by
  have := hX.finite_face
  exact Quotient.finite _

/-- A face `R` with `R = A ∩ B` lies in `A` and in `B`, and contains every face below both. -/
private theorem le_of_coe_eq_inter {R A B : Face X} (h : (R : Set E) = (A : Set E) ∩ B) :
    R ≤ A ∧ R ≤ B ∧ ∀ C : Face X, C ≤ A → C ≤ B → C ≤ R :=
  ⟨fun _ hy ↦ (h.subset hy).1, fun _ hy ↦ (h.subset hy).2,
    fun _ hA hB _ hy ↦ h.superset ⟨hA hy, hB hy⟩⟩

/-- A facet of type `A` or `D` (a face of rank `5`) has `8` or `9` vertices and charge `0`
(product type faces (d)). -/
private theorem typeA_or_typeD (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 5) :
    (CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1) →
      (extremePoints ℝ (G : Set E)).ncard = 8 ∧ charge (G : Set E) = 0) ∧
    (CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2) →
      (extremePoints ℝ (G : Set E)).ncard = 9 ∧ charge (G : Set E) = 0) := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 4) hG
  exact ⟨fun hA ↦ ⟨(CombEquiv.signature_typeA hGp h4 hA).1,
      (CombEquiv.signature_typeA hGp h4 hA).2.2.1⟩,
    fun hD ↦ ⟨(CombEquiv.signature_typeD hGp h4 hD).1, (CombEquiv.signature_typeD hGp h4 hD).2.2.1⟩⟩

/-- No antipodal facet pair is both an `A` node and a `D` node (`8 ≠ 9` vertices). -/
private theorem not_isTypeDPair_of_isSourcePair (hX : PolytopeSet X) {π : AntipodalPairs X 5}
    (hA : IsSourcePair π) : ¬ IsTypeDPair π := by
  obtain ⟨F, rfl, hA⟩ := hA
  intro hD
  have h8 := ((typeA_or_typeD hX F.property).1 hA).1
  rw [((typeA_or_typeD hX F.property).2 ((isTypeDPair_mk_iff F).1 hD)).1] at h8
  omega

/-! ### (a) and (b) -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **D square payment (a)**: let `X` be a full-dimensional polytope in a five-dimensional
space, centred at `0` and centrally symmetric, with at most `20` vertices. If two different facets
`F` and `G` of type `D = Δ₂ × Δ₂` contain a common square `C` (a face of rank `3` with four
vertices), then `F ∩ G` is a ridge (a face of rank `4`).

`G ≠ -F` since `∅ ≠ C ⊆ F ∩ G` and `F ∩ -F = ∅`; so `F ∩ G` or `F ∩ -G` is a ridge `R`
(`CentralAt.exists_ridge_eq_inter_of_combEquiv_D`). If `R = F ∩ -G`, the six vertices of `R ⊆ -G`
and the four of `C ⊆ G` would be disjoint vertices of `F`, which has nine. -/
theorem exists_ridge_eq_inter_of_combEquiv_D_of_square
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F G C : Face X} (hF : F.rank = 5)
    (hG : G.rank = 5) (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    (hD' : CombEquiv (G : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hFG : F ≠ G)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hCG : C ≤ G) :
    ∃ R : Face X, R.rank = 4 ∧ (R : Set E) = (F : Set E) ∩ G := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  have hGX := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  obtain ⟨h9, -, h6, -⟩ := hX.ridges_of_combEquiv_D hD
  obtain ⟨x, hx⟩ := C.nonempty_of_rank_eq_add_one (k := 2) hC
  have hGF' : (G : Set E) ≠ -(F : Set E) := fun h ↦
    (hc.inter_neg_eq_empty F.isFaceOf hFX).subset
      ⟨hCF hx, show x ∈ -(F : Set E) by rw [← h]; exact hCG hx⟩
  obtain ⟨R, hR, hRe | hRe⟩ := hc.exists_ridge_eq_inter_of_combEquiv_D hX hfull h5 h20 hF hD hG
    (fun h ↦ hFG (SetLike.coe_injective h).symm) hGF' (Or.inl (hX.ridges_of_combEquiv_D hD').1.ge)
  · exact ⟨R, hR, hRe⟩
  -- `R = F ∩ -G`: six vertices of `R` and four of `C`, disjoint, in the nine of `F`
  exfalso
  have hRF : R ≤ F := fun _ hy ↦ (hRe.subset hy).1
  have hsubF : ∀ K : Face X, K ≤ F → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (F : Set E) :=
    fun K hK ↦ (K.isFaceOf.of_subset F.isFaceOf hK).isExtreme.extremePoints_subset_extremePoints
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (C : Set E)) :=
    Set.disjoint_left.2 fun y hyR hyC ↦ (hc.inter_neg_eq_empty G.isFaceOf hGX).subset
      ⟨hCG (extremePoints_subset hyC), (hRe.subset (extremePoints_subset hyR)).2⟩
  have hle := ncard_le_ncard (union_subset (hsubF R hRF) (hsubF C hCF)) (hfin F)
  rw [ncard_union_eq hdisj (hfin R) (hfin C), h6 R hR hRF, hC4, h9] at hle
  omega

omit [FiniteDimensional ℝ E] in
/-- **D square payment (b)**: with `X` as in (a), a nontriangular square `C` (a face of rank
`3` with four vertices, not in exactly three facets) lies in at most two facets of type `D`.

Three such facets `H₁, H₂, H₃` would pairwise meet in ridges `R_ij = H_i ∩ H_j ⊇ C` by (a).
`R₁₂ ≠ R₁₃`, since the ridge `R₁₂` lies in only one facet other than `H₁`
(`CentralAt.existsUnique_ridge_neighbour`); so the triangle test (`PolytopeSet.triangle_test`, with
`H₂ ∩ H₃ = R₂₃ ≠ C`) gives `q_C = 3`. -/
theorem natCard_typeD_facets_le_two
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {C : Face X} (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hq : facetMult X (C : Set E) ≠ 3) :
    Nat.card {H : Face X // H.rank = 5 ∧ C ≤ H ∧
      CombEquiv (H : Set E) (simplexModel 2 ×ˢ simplexModel 2)} ≤ 2 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {H : Face X // H.rank = 5 ∧ C ≤ H ∧
    CombEquiv (H : Set E) (simplexModel 2 ×ˢ simplexModel 2)}
  rw [Nat.card_eq_fintype_card]
  by_contra! h3
  obtain ⟨⟨H₁, hH₁, hCH₁, hD₁⟩, ⟨H₂, hH₂, hCH₂, hD₂⟩, ⟨H₃, hH₃, hCH₃, hD₃⟩, h12, h13, h23⟩ :=
    Fintype.two_lt_card_iff.1 h3
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hne : ∀ {A B : Face X} {hA hB}, (⟨A, hA⟩ : {H : Face X // H.rank = 5 ∧ C ≤ H ∧
      CombEquiv (H : Set E) (simplexModel 2 ×ˢ simplexModel 2)}) ≠ ⟨B, hB⟩ → A ≠ B :=
    fun h e ↦ h (Subtype.ext e)
  obtain ⟨R₁₂, hR₁₂, h₁₂⟩ := exists_ridge_eq_inter_of_combEquiv_D_of_square hX hfull hc h5 h20
    hH₁ hH₂ hD₁ hD₂ (hne h12) hC hC4 hCH₁ hCH₂
  obtain ⟨R₁₃, hR₁₃, h₁₃⟩ := exists_ridge_eq_inter_of_combEquiv_D_of_square hX hfull hc h5 h20
    hH₁ hH₃ hD₁ hD₃ (hne h13) hC hC4 hCH₁ hCH₃
  obtain ⟨R₂₃, hR₂₃, h₂₃⟩ := exists_ridge_eq_inter_of_combEquiv_D_of_square hX hfull hc h5 h20
    hH₂ hH₃ hD₂ hD₃ (hne h23) hC hC4 hCH₂ hCH₃
  obtain ⟨hR₁₂H₁, hR₁₂H₂, hCR₁₂⟩ := le_of_coe_eq_inter h₁₂
  obtain ⟨hR₁₃H₁, hR₁₃H₃, hCR₁₃⟩ := le_of_coe_eq_inter h₁₃
  -- `R₁₂ ≠ R₁₃`: the ridge `R₁₂` lies in only one facet other than `H₁`
  have hR : R₁₂ ≠ R₁₃ := by
    rintro rfl
    obtain ⟨N, -, hN⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull (by omega)
      (hH₁.trans h5.symm) (by rw [hR₁₂, h5]) hR₁₂H₁
    exact hne h23 ((hN H₂ ⟨hH₂.trans h5.symm, hR₁₂H₂, (hne h12).symm⟩).trans
      (hN H₃ ⟨hH₃.trans h5.symm, hR₁₃H₃, (hne h13).symm⟩).symm)
  -- the triangle test
  have hq3 := (hX.triangle_test hd (by rw [hC]) hH₁ hCH₁ (by rw [hR₁₂]) (by rw [hR₁₃]) hR
    (hCR₁₂ C hCH₁ hCH₂) (hCR₁₃ C hCH₁ hCH₃) hR₁₂H₁ hR₁₃H₁ hH₂ hH₃ hR₁₂H₂ hR₁₃H₃
    (hne h12).symm (hne h13).symm).2 fun h ↦ by
      have := congrArg Face.rank (SetLike.coe_injective (h₂₃.trans h) : R₂₃ = C)
      omega
  exact hq ((facetMult_coe C).trans hq3)

/-! ### (c): the payment -/

omit [FiniteDimensional ℝ E] in
/-- D square payment (b), the orbit form: a nontriangular square orbit `σ` is contained in at
most two pairs of a set `𝒟` of `D` nodes. Each such pair has a facet containing the lift
`Quotient.out σ` (the facet or its negative), of type `D`, and the pair is the pair of that facet;
so (b) applies. -/
private theorem card_filter_squareIn_le_two (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ X).ncard ≤ 20)
    {𝒟 : Finset (AntipodalPairs X 5)} (h𝒟 : ∀ π ∈ 𝒟, IsTypeDPair π) {σ : AntipodalPairs X 3}
    [DecidablePred (SquareIn σ ·)] (hσ : 4 ≤ orbitFacetMult σ) :
    (𝒟.filter (SquareIn σ ·)).card ≤ 2 := by
  rcases (𝒟.filter (SquareIn σ ·)).eq_empty_or_nonempty with h | ⟨π₀, hπ₀⟩
  · simp [h]
  have := hX.finite_face
  have hC4 : (extremePoints ℝ ((Quotient.out σ).val : Set E)).ncard = 4 := by
    obtain ⟨C', F', hC', -, h4, -⟩ := (Finset.mem_filter.1 hπ₀).2
    rcases coe_eq_or_eq_neg ((Quotient.out_eq σ).trans hC'.symm) with h | h
    · rw [h, h4]
    · rw [h, extremePoints_neg, ncard_neg, h4]
  let f : {H : Face X // H.rank = 5 ∧ (Quotient.out σ).val ≤ H ∧
      CombEquiv (H : Set E) (simplexModel 2 ×ˢ simplexModel 2)} → AntipodalPairs X 5 :=
    fun H ↦ Quotient.mk _ ⟨H.val, H.property.1⟩
  have hsub : ((𝒟.filter (SquareIn σ ·) : Finset _) : Set (AntipodalPairs X 5)) ⊆ range f := by
    intro π hπ
    obtain ⟨hπ𝒟, C', F', hC', rfl, -, hle⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hπ)
    have hDF := (isTypeDPair_mk_iff F').1 (h𝒟 _ hπ𝒟)
    rcases coe_eq_or_eq_neg ((Quotient.out_eq σ).trans hC'.symm) with h | h
    · exact ⟨⟨F'.val, F'.property, fun x hx ↦ hle (show x ∈ (C'.val : Set E) by rw [← h]; exact hx),
          hDF⟩,
        rfl⟩
    · refine ⟨⟨(negRk hc F').val, (negRk hc F').property, fun x hx ↦ ?_, combEquiv_neg hDF⟩,
          mk_negRk hc F'⟩
      have hx' : x ∈ ((Quotient.out σ).val : Set E) := hx
      rw [h] at hx'
      exact Set.mem_neg.2 (hle (Set.mem_neg.1 hx'))
  calc (𝒟.filter (SquareIn σ ·)).card
      = ((𝒟.filter (SquareIn σ ·) : Finset _) : Set (AntipodalPairs X 5)).ncard :=
        (ncard_coe_finset _).symm
    _ ≤ (range f).ncard := ncard_le_ncard hsub (toFinite _)
    _ ≤ (univ : Set {H : Face X // H.rank = 5 ∧ (Quotient.out σ).val ≤ H ∧
          CombEquiv (H : Set E) (simplexModel 2 ×ˢ simplexModel 2)}).ncard := by
        rw [← image_univ]
        exact ncard_image_le (toFinite _)
    _ ≤ 2 := by
        rw [ncard_univ]
        refine natCard_typeD_facets_le_two hX hfull hc h5 h20 (Quotient.out σ).property hC4 ?_
        have : 4 ≤ facetMult X ((Quotient.out σ).val : Set E) := hσ
        omega

/-- **D square payment (c)**: with `X` as in (a), for every set `𝒟` of `D` nodes,
`∑_{π ∈ 𝒟} ⌈t_π / 2⌉ ≤ V`, where `t_π = t(F)` (`simpleRidgeCount`) is read at the chosen
representative `F` of `π` and `⌈t / 2⌉ = (t + 1) / 2` in `ℤ`.

`⌈t(F) / 2⌉ ≤ N(F)` by D squares (b), and `N(F)` is the number of nontriangular square
orbits contained in `π` (`CentralAt.ncard_nontriangularSquareIn`). Counting the pairs `(π, σ)` by
`σ`, each nontriangular orbit is contained in at most two pairs of `𝒟` (the orbit form of (b)),
and `2 |𝒯| ≤ V` for the set `𝒯` of these orbits (`CentralAt.two_mul_ncard_le_polygonDefect`). -/
theorem sum_simpleRidgeCount_div_two_le_polygonDefect
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) (𝒟 : Finset (AntipodalPairs X 5))
    (h𝒟 : ∀ π ∈ 𝒟, IsTypeDPair π) :
    ∑ π ∈ 𝒟, ((simpleRidgeCount (Quotient.out π).val : ℤ) + 1) / 2 ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 3
  have := Fintype.ofFinite (AntipodalPairs X 3)
  set 𝒯 : Set (AntipodalPairs X 3) := {σ | 4 ≤ orbitFacetMult σ ∧ ∃ π ∈ 𝒟, SquareIn σ π}
    with h𝒯
  have hV := two_mul_ncard_le_polygonDefect hX hfull hc h5 𝒯
    fun σ ⟨h4, _, _, C, _, hC, _, hC4, _⟩ ↦ ⟨⟨C, hC, hC4⟩, h4⟩
  -- each pair: `⌈t / 2⌉ ≤ N`
  have hπ : ∀ π ∈ 𝒟, ((simpleRidgeCount (Quotient.out π).val : ℤ) + 1) / 2 ≤
      ∑ σ, if SquareIn σ π ∧ 4 ≤ orbitFacetMult σ then (1 : ℤ) else 0 := by
    intro π hπ
    have hD := (isTypeDPair_mk_iff (Quotient.out π)).1 (by rw [mk_out]; exact h𝒟 π hπ)
    have ht := simpleRidgeCount_le_two_mul_natCard_nontriangular hX hfull hc h5 h20
      (Quotient.out π).property hD
    have hN := ncard_nontriangularSquareIn hX hfull hc h5 (Quotient.out π).property
    rw [show (Quotient.mk _ ⟨(Quotient.out π).val,
        (Quotient.out π).property⟩ : AntipodalPairs X 5) = π
      from Quotient.out_eq π] at hN
    rw [← Finset.natCast_card_filter, ← Set.toFinset_ofPred, ← Set.ncard_eq_toFinset_card', hN]
    omega
  -- each orbit: at most two pairs
  have hσ : ∀ σ, (∑ π ∈ 𝒟, if SquareIn σ π ∧ 4 ≤ orbitFacetMult σ then (1 : ℤ) else 0) ≤
      if σ ∈ 𝒯 then 2 else 0 := by
    intro σ
    by_cases h4 : 4 ≤ orbitFacetMult σ
    · simp only [h4, and_true]
      rw [← Finset.natCast_card_filter]
      split_ifs with hσ𝒯
      · exact_mod_cast card_filter_squareIn_le_two hX hfull hc h5 h20 h𝒟 h4
      · rw [Finset.filter_eq_empty_iff.2 fun π hπ hS ↦ hσ𝒯 ⟨h4, π, hπ, hS⟩]
        simp
    · simp only [h4, and_false, ite_false, Finset.sum_const_zero]
      split_ifs <;> norm_num
  calc ∑ π ∈ 𝒟, ((simpleRidgeCount (Quotient.out π).val : ℤ) + 1) / 2
      ≤ ∑ π ∈ 𝒟, ∑ σ, if SquareIn σ π ∧ 4 ≤ orbitFacetMult σ then (1 : ℤ) else 0 :=
        Finset.sum_le_sum hπ
    _ = ∑ σ, ∑ π ∈ 𝒟, if SquareIn σ π ∧ 4 ≤ orbitFacetMult σ then (1 : ℤ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ σ, if σ ∈ 𝒯 then (2 : ℤ) else 0 := Finset.sum_le_sum fun σ _ ↦ hσ σ
    _ = 2 * (𝒯.ncard : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card',
          Set.filter_mem_univ_eq_toFinset, mul_comm]
    _ ≤ polygonDefect X := hV

/-! ### (d) and (e) -/

omit [FiniteDimensional ℝ E] in
/-- D square payment (d), the ridge of a prism neighbour: for a facet `F` of type `D` and a
facet `G ∉ {F, -F}` with at least nine vertices or of type `A`, some ridge `R ≤ F` has its
neighbour in `{G, -G}`. `F ∩ G` or `F ∩ -G` is a ridge
(`CentralAt.exists_ridge_eq_inter_of_combEquiv_D`), and ridge neighbours (c) identifies the
neighbour. -/
private theorem exists_ridge_of_prism_neighbour (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ X).ncard ≤ 20)
    {F G : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hG : G.rank = 5)
    (hGF : (G : Set E) ≠ F) (hGF' : (G : Set E) ≠ -(F : Set E))
    (hG9 : 9 ≤ (extremePoints ℝ (G : Set E)).ncard ∨
      CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    ∃ R : Face X, R.rank = 4 ∧ R ≤ F ∧ ∀ N : Face X, N.rank = 5 → R ≤ N → N ≠ F →
      (N : Set E) = G ∨ (N : Set E) = -(G : Set E) := by
  obtain ⟨R, hR, hRe | hRe⟩ :=
    hc.exists_ridge_eq_inter_of_combEquiv_D hX hfull h5 h20 hF hD hG hGF hGF' hG9
  · refine ⟨R, hR, (le_of_coe_eq_inter hRe).1, fun N hN hRN hNF ↦ Or.inl ?_⟩
    rw [CentralAt.eq_ridge_neighbour_of_inter_eq hX hfull (by omega) (hF.trans h5.symm)
      (by rw [hR, h5]) (le_of_coe_eq_inter hRe).1 (hG.trans h5.symm) (hN.trans h5.symm) hRN hNF
      (fun h ↦ hGF (congrArg _ h)) hRe.symm]
  · have hRF : R ≤ F := fun _ hy ↦ (hRe.subset hy).1
    refine ⟨R, hR, hRF, fun N hN hRN hNF ↦ Or.inr ?_⟩
    rw [CentralAt.eq_neg_ridge_neighbour_of_inter_neg_eq hX hc hfull (by omega)
      (hF.trans h5.symm) (by rw [hR, h5]) hRF (hG.trans h5.symm) (hN.trans h5.symm) hRN hNF hGF'
      hRe.symm, neg_neg]

omit [FiniteDimensional ℝ E] in
/-- D square payment (d), `t(F) ≥ (d - 1) + A` for a facet `F` of type `D`. Every `D` node
other than `{F, -F}` and every `A` node `π'` has a representative `G ∉ {F, -F}`; the ridge `R` of
`exists_ridge_of_prism_neighbour` has its neighbour in `π'`, simple by
Product type faces (d), so `R` is counted by `t(F)` and determines `π'`. -/
private theorem ncard_sub_one_add_le_simpleRidgeCount (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ X).ncard ≤ 20)
    {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) - 1 +
      {π : AntipodalPairs X 5 | IsSourcePair π}.ncard ≤ simpleRidgeCount F := by
  classical
  have := hX.finite_face
  have := finite_antipodalPairs hX 5
  set π₀ : AntipodalPairs X 5 := Quotient.mk _ ⟨F, hF⟩ with hπ₀
  -- the neighbour across a counted ridge
  have hex : ∀ R : {R : Face X // R.rank = 4 ∧ R ≤ F ∧
      ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0},
      ∃ N : Face X, N.rank = 5 ∧ R.val ≤ N ∧ N ≠ F := fun R ↦ by
    obtain ⟨N, ⟨hN, hRN, hNF⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull (by omega)
      (hF.trans h5.symm) (by rw [R.property.1, h5]) R.property.2.1
    exact ⟨N, hN.trans h5, hRN, hNF⟩
  choose N hN using hex
  let g : {R : Face X // R.rank = 4 ∧ R ≤ F ∧
      ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0} →
      AntipodalPairs X 5 := fun R ↦ Quotient.mk _ ⟨N R, (hN R).1⟩
  set S : Set (AntipodalPairs X 5) := {π | (IsTypeDPair π ∧ π ≠ π₀) ∨ IsSourcePair π} with hS
  have hsub : S ⊆ range g := by
    intro π hπ
    have hπ₀π : π ≠ π₀ := by
      rcases hπ with h | hA
      · exact h.2
      · rintro rfl
        exact not_isTypeDPair_of_isSourcePair hX hA ((isTypeDPair_mk_iff ⟨F, hF⟩).2 hD)
    set G := Quotient.out π with hG
    have hGπ : (Quotient.mk (antipodalSetoid X 5) G : AntipodalPairs X 5) = π := mk_out π
    -- `G ∉ {F, -F}`, since `π ≠ π₀`
    have hGF : (G.val : Set E) ≠ F := fun h ↦
      hπ₀π (hGπ.symm.trans (Quotient.sound (Or.inl h.symm)))
    have hGF' : (G.val : Set E) ≠ -(F : Set E) := fun h ↦
      hπ₀π (hGπ.symm.trans (Quotient.sound (Or.inr (by rw [h, neg_neg]))))
    -- `G` has type `D` or `A`, so nine vertices or type `A`, and charge `0`
    have hty : (9 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∨
        CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1)) ∧
          charge (G.val : Set E) = 0 := by
      rcases hπ with ⟨hDπ, -⟩ | hA
      · have := (typeA_or_typeD hX G.property).2 ((isTypeDPair_mk_iff G).1 (by rw [hGπ]; exact hDπ))
        exact ⟨Or.inl this.1.ge, this.2⟩
      · have hA' := (CentralAt.isSourcePair_mk_iff G).1 (by rw [hGπ]; exact hA)
        exact ⟨Or.inr hA', ((typeA_or_typeD hX G.property).1 hA').2⟩
    obtain ⟨R, hR, hRF, hRN⟩ :=
      exists_ridge_of_prism_neighbour hX hfull hc h5 h20 hF hD G.property hGF hGF' hty.1
    have hu : ∀ N' : Face X, N'.rank = 5 → R ≤ N' → N' ≠ F → charge (N' : Set E) = 0 :=
      fun N' hN' hRN' hN'F ↦ by
        rcases hRN N' hN' hRN' hN'F with h | h
        · rw [h, hty.2]
        · rw [h, charge_neg, hty.2]
    let R' : {R : Face X // R.rank = 4 ∧ R ≤ F ∧
        ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0} := ⟨R, hR, hRF, hu⟩
    refine ⟨R', (Quotient.sound ?_).trans hGπ⟩
    rcases hRN (N R') (hN R').1 (hN R').2.1 (hN R').2.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  have hle : S.ncard ≤ simpleRidgeCount F :=
    calc S.ncard ≤ (range g).ncard := ncard_le_ncard hsub (toFinite _)
      _ ≤ (univ : Set {R : Face X // R.rank = 4 ∧ R ≤ F ∧
            ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0}).ncard := by
          rw [← image_univ]
          exact ncard_image_le (toFinite _)
      _ = simpleRidgeCount F := ncard_univ _
  -- `S` is the disjoint union of the other `D` nodes and the `A` nodes
  have hdisj : Disjoint ({π : AntipodalPairs X 5 | IsTypeDPair π} \ {π₀})
      {π : AntipodalPairs X 5 | IsSourcePair π} :=
    Set.disjoint_left.2 fun _ hD hA ↦ not_isTypeDPair_of_isSourcePair hX hA hD.1
  have hS' : S.ncard = ({π : AntipodalPairs X 5 | IsTypeDPair π} \ {π₀}).ncard +
      {π : AntipodalPairs X 5 | IsSourcePair π}.ncard :=
    ncard_union_eq hdisj (toFinite _) (toFinite _)
  have hd1 := ncard_sdiff_singleton_add_one (show π₀ ∈ {π : AntipodalPairs X 5 | IsTypeDPair π}
    from (isTypeDPair_mk_iff ⟨F, hF⟩).2 hD) (toFinite _)
  omega

/-- **D square payment (d)**: with `X` as in (a), let `d` be the number of `D` nodes and `A`
the number of `A` nodes (source pairs) of `X`. Then `d ⌈(d - 1 + A) / 2⌉ ≤ V`, with
`⌈s / 2⌉ = (s + 1) / 2` in `ℤ`.

For every `D` node `π = {F, -F}`, `t(F) ≥ d - 1 + A`: every other `D` node and every `A` node
`π'` has a facet `G` with `F ∩ G` or `F ∩ -G` a ridge `R` of `F` (product cap (b)); the
neighbour of `F` across `R` lies in `π'`, so it is simple and determines `π'`. Then (c) with all
`D` nodes, since `s ↦ ⌈s / 2⌉` is nondecreasing. -/
theorem ncard_typeD_mul_le_polygonDefect
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) :
    ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) *
        ((({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) - 1 +
          {π : AntipodalPairs X 5 | IsSourcePair π}.ncard + 1) / 2) ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 5
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have hmem : ∀ π ∈ {π : AntipodalPairs X 5 | IsTypeDPair π}.toFinset, IsTypeDPair π :=
    fun π hπ ↦ by rwa [Set.mem_toFinset] at hπ
  have key : ∀ π ∈ {π : AntipodalPairs X 5 | IsTypeDPair π}.toFinset,
      (({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) - 1 +
        {π : AntipodalPairs X 5 | IsSourcePair π}.ncard + 1) / 2 ≤
          ((simpleRidgeCount (Quotient.out π).val : ℤ) + 1) / 2 := by
    intro π hπ
    have hD := (isTypeDPair_mk_iff (Quotient.out π)).1 (by rw [mk_out]; exact hmem π hπ)
    have := ncard_sub_one_add_le_simpleRidgeCount hX hfull hc h5 h20 (Quotient.out π).property hD
    omega
  have h := Finset.card_nsmul_le_sum _ _ _ key
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at h
  exact h.trans (sum_simpleRidgeCount_div_two_le_polygonDefect hX hfull hc h5 h20 _ hmem)

/-- **D square payment (e)**: with `X` as in (a), if every facet of `X` is simple (charge
`0`), then `3 d ≤ V` for the number `d` of `D` nodes. Every ridge of a facet `F` of type `D` has
a simple neighbour, so `t(F) = 6` (product cap (a)) and `⌈6 / 2⌉ = 3`; then (c) with all `D`
nodes. -/
theorem three_mul_ncard_typeD_le_polygonDefect
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20)
    (hsimple : ∀ G : Face X, G.rank = 5 → charge (G : Set E) = 0) :
    3 * ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 5
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have hmem : ∀ π ∈ {π : AntipodalPairs X 5 | IsTypeDPair π}.toFinset, IsTypeDPair π :=
    fun π hπ ↦ by rwa [Set.mem_toFinset] at hπ
  have key : ∀ π ∈ {π : AntipodalPairs X 5 | IsTypeDPair π}.toFinset,
      (3 : ℤ) ≤ ((simpleRidgeCount (Quotient.out π).val : ℤ) + 1) / 2 := by
    intro π hπ
    have hD := (isTypeDPair_mk_iff (Quotient.out π)).1 (by rw [mk_out]; exact hmem π hπ)
    have h6 : simpleRidgeCount (Quotient.out π).val = 6 := by
      rw [← (hX.ridges_of_combEquiv_D hD).2.1]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun R ↦
        ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun G hG _ _ ↦ hsimple G hG⟩⟩)
    rw [h6]
    norm_num
  have h := Finset.card_nsmul_le_sum _ _ _ key
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm] at h
  exact h.trans (sum_simpleRidgeCount_div_two_le_polygonDefect hX hfull hc h5 h20 _ hmem)

end CentralAt

end KalaiD5
