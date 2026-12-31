/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.TwentyTwentyShore
public import LeanPool.KalaiD5.Endpoints.ProductSquarePayment
public import LeanPool.KalaiD5.Endpoints.ZeroChargeTwenty
public import LeanPool.KalaiD5.LocalGeometry.E2PrismFacets
public import LeanPool.KalaiD5.LocalGeometry.SmallChargeStress
public import LeanPool.KalaiD5.LocalGeometry.UnitStressAntipodes

/-!
# The facets of a saturated `(20,20)` shore, and `D` nodes next to an `E₂` facet

A saturated shore is a full-dimensional polytope `X` centred at `0` in a five-dimensional space with
`f₀ = f₄ = 20` and `x(X) = x(X°) = 20`. For a facet `F` write `(v, u, z, e, g)` for
`(vertexSurplus, charge, flagDefect, facetSurplus, toricG2)`.

* `CentralAt.twenty_twenty_facet_signature` (twenty twenty nodes): at `u = 0`, `z = 0` and
  `(v, e, g)` is `(0, 0, 0)`, `(3, 1, 0)` with type `A`, or `(4, 1, 1)` with type `D`; at `u ≥ 1`,
  `v ≤ 5`, `0 ≤ g ≤ u - 1`, `z ≤ 3 u`, `e ≤ 2 u`; at `u = 1`, `z ≤ 1`; at `u = z = 1`,
  `(v, e) = (1, 1)` or `(4, 2)`.
* `CombEquiv.typeD_ridge_prism` (twenty twenty E2 D (a)): every face of rank `4` of a polytope
  of type `D = Δ₂ × Δ₂` has type `Pr = Δ₂ × Δ₁`; a `decide` fact on `WithBot (PairFace 2 2)` as for
  `CombEquiv.typeD_squares`, then `PolytopeSet.combEquiv_prism_of_counts`.
* `CentralAt.ncard_typeD_le_two_of_E2` (twenty twenty E2 D (b)): if `f₀(X) ≤ 20` and a facet
  `G` has `(v, u) = (4, 1)`, there are at most two `D` nodes. Each `D` node `{F, -F}` has a
  representative `F'` with `F' ∩ G` a ridge, a facet of `G` of type `Pr`; the ridge lies in exactly
  two facets of `X`, so `π ↦ F' ∩ G` is injective into the two prism facets of `G`
  (`PolytopeSet.natCard_prism_facets_of_E2`).
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Twenty twenty E2 D (a): the ridges of a type `D` polytope -/

private theorem typeD_card_facets_of_ridge :
    ∀ w : WithBot (PairFace 2 2), rkB w = 4 →
      (Finset.univ.filter fun z : WithBot (PairFace 2 2) ↦ z ≤ w ∧ rkB z = 3).card = 5 := by
  decide

/-- **Twenty twenty E2 D (a)**: every face of rank `4` of a polytope of type
`D = Δ₂ × Δ₂` has type `Pr = Δ₂ × Δ₁`. -/
theorem CombEquiv.typeD_ridge_prism {X : Set E} (hX : PolytopeSet X)
    (hD : CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) {R : Face X} (hR : R.rank = 4) :
    CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  obtain ⟨Θ, h⟩ := exists_pairIso_of_combEquiv hX hD
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hd : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one R (k := 3) hR
  have h6 := (CombEquiv.typeD_faces hX hD).2.1 R hR
  have h5 : Nat.card {G : Face (R : Set E) // G.rank = 3} = 5 := by
    rw [Face.natCard_rank_eq R 3]
    have := natCard_face_eq hX h (fun z a _ ↦ z ≤ Θ R ∧ a = 3)
    simp only [Θ.le_iff_le] at this
    have hc : Nat.card {K : Face X // (K : Set E) ⊆ R ∧ K.rank = 3} =
        Nat.card {K : Face X // K ≤ R ∧ K.rank = 3} := rfl
    rw [hc, this]
    rw [rank_eq_rkB h] at hR
    exact typeD_card_facets_of_ridge _ hR
  exact hRp.combEquiv_prism_of_counts hd h6 h5

namespace CentralAt

/-! ### Twenty twenty nodes: the signature of a facet of a saturated shore -/

/-- **Twenty twenty nodes**: the signature of a facet `F` of a saturated shore. (a) At
`u = 0`: `z = 0`, and `(v, e, g) = (0, 0, 0)`, or `(3, 1, 0)` with type `A`, or `(4, 1, 1)` with
type `D`. (b) At `u ≥ 1`: `v ≤ 5`, `0 ≤ g ≤ u - 1`, `z ≤ 3 u`, `e ≤ 2 u`; at `u = 1`, `z ≤ 1`.
(c) At `u = z = 1`: `(v, e) = (1, 1)` or `(4, 2)`. -/
theorem twenty_twenty_facet_signature [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hn : fv X 1 = 20)
    (hm : fv X 5 = 20) (hx : excess X = 20) (hy : excess (polar X) = 20) {F : Face X}
    (hF : F.rank = 5) :
    (charge (F : Set E) = 0 → flagDefect (F : Set E) = 0 ∧
      ((vertexSurplus (F : Set E) = 0 ∧ facetSurplus (F : Set E) = 0 ∧
          toricG2 (F : Set E) = 0) ∨
        (vertexSurplus (F : Set E) = 3 ∧ facetSurplus (F : Set E) = 1 ∧
          toricG2 (F : Set E) = 0 ∧ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) ∨
        (vertexSurplus (F : Set E) = 4 ∧ facetSurplus (F : Set E) = 1 ∧
          toricG2 (F : Set E) = 1 ∧ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)))) ∧
    (1 ≤ charge (F : Set E) → vertexSurplus (F : Set E) ≤ 5 ∧ 0 ≤ toricG2 (F : Set E) ∧
      toricG2 (F : Set E) ≤ charge (F : Set E) - 1 ∧
      flagDefect (F : Set E) ≤ 3 * charge (F : Set E) ∧
      facetSurplus (F : Set E) ≤ 2 * charge (F : Set E)) ∧
    (charge (F : Set E) = 1 → flagDefect (F : Set E) ≤ 1) ∧
    (charge (F : Set E) = 1 → flagDefect (F : Set E) = 1 →
      (vertexSurplus (F : Set E) = 1 ∧ facetSurplus (F : Set E) = 1) ∨
        (vertexSurplus (F : Set E) = 4 ∧ facetSurplus (F : Set E) = 2)) := by
  obtain ⟨-, -, h60, -, -, -, -, -, -, -, -, -, hu2⟩ :=
    twenty_twenty_shore_ledger hX hfull hc h5 hn hm hx hy
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (k := 4) hF
  have hv5 := vertexSurplus_le_five_of_twenty hX hfull hc h5 hn hm F hF
  have hv0 := hFp.vertexSurplus_nonneg h4
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  have hz0 := hFp.flagDefect_nonneg h4
  have he0 := hFp.facetSurplus_nonneg h4
  have hg0 := hFp.toricG2_nonneg (by omega)
  have hid := hFp.toricG2_eq_of_finrank_eq_four h4
  have hz3 := hFp.flagDefect_le_three_mul_charge h4
  have hu2' : charge (F : Set E) ≤ 2 := hu2 (Quotient.mk _ ⟨F, hF⟩)
  have hf0 : (extremePoints ℝ X).ncard ≤ 20 := by
    have := hX.natCard_rank_eq_one
    simp only [fv] at hn
    omega
  have hg1 : charge (F : Set E) = 1 → toricG2 (F : Set E) = 0 := fun hu ↦
    toricG2_eq_zero_of_charge_eq_one hX hc hfull h5 hf0 (by simp only [fv] at h60; omega) hF hu
  have hg2 : toricG2 (F : Set E) ≤ 1 :=
    hFp.toricG2_le_one_of_charge_le_two h4 hv5 hu2'
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ hFp.flagDefect_le_one_of_charge_eq_one h4 hu,
    fun hu hz ↦ ?_⟩
  · have h10 : (extremePoints ℝ (F : Set E)).ncard ≤ 10 := by
      simp only [vertexSurplus] at hv5
      omega
    rcases hFp.combEquiv_of_charge_eq_zero h4 hu h10 with hS | hA | hD
    · obtain ⟨-, hv, -, hz, he, hg⟩ := hS.signature_simplex hFp h4
      exact ⟨hz, Or.inl ⟨hv, he, hg⟩⟩
    · obtain ⟨-, hv, -, hz, he, hg⟩ := hA.signature_typeA hFp h4
      exact ⟨hz, Or.inr (Or.inl ⟨hv, he, hg, hA⟩)⟩
    · obtain ⟨-, hv, -, hz, he, hg⟩ := hD.signature_typeD hFp h4
      exact ⟨hz, Or.inr (Or.inr ⟨hv, he, hg, hD⟩)⟩
  · have hg3 : toricG2 (F : Set E) ≤ charge (F : Set E) - 1 := by
      by_cases h1 : charge (F : Set E) = 1
      · have := hg1 h1
        omega
      · omega
    have hz1 : charge (F : Set E) = 1 → flagDefect (F : Set E) ≤ 1 := fun h ↦
      hFp.flagDefect_le_one_of_charge_eq_one h4 h
    refine ⟨hv5, hg0, hg3, hz3, ?_⟩
    by_cases h1 : charge (F : Set E) = 1
    · have := hz1 h1
      omega
    · omega
  · have hg := hg1 hu
    omega

end CentralAt

/-! ### Twenty twenty E2 D (b): the `D` nodes next to an `E₂` facet -/

/-- A ridge `F ∩ G` of a facet `F` of type `D`, lying in a facet `G`, is a facet of `G` of type
`Pr = Δ₂ × Δ₁` (`CombEquiv.typeD_ridge_prism`); `F` and `G` are faces of `X`. -/
private theorem exists_prism_facet_of_inter {X : Set E} (hX : PolytopeSet X) {F G R : Face X}
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) (hR : R.rank = 4)
    (hRe : (R : Set E) = (F : Set E) ∩ G) :
    ∃ K : Face (G : Set E), K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1) ∧
      (K : Set E) = (F : Set E) ∩ G := by
  have hRF : (R : Set E) ⊆ F := hRe ▸ inter_subset_left
  have hRG : (R : Set E) ⊆ G := hRe ▸ inter_subset_right
  let R₁ : Face (F : Set E) := ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩
  have hR₁ : R₁.rank = 4 := (Face.rank_eq_of_coe_eq rfl).trans hR
  refine ⟨⟨R, R.isFaceOf.of_subset G.isFaceOf hRG⟩, (Face.rank_eq_of_coe_eq rfl).trans hR,
    CombEquiv.typeD_ridge_prism (F.isFaceOf.polytopeSet hX) hD hR₁, hRe⟩

namespace CentralAt

/-- A `D` node `{F, -F}` of a centrally symmetric shore with a facet `G` of at least nine vertices,
`G ∉ {F, -F}`, has a facet `F'` among `F, -F` with `F' ∩ G` a face of rank `4`, and `F'` is of
type `D`. -/
private theorem exists_rep_ridge_of_typeD {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {G : Face X} (hG : G.rank = 5)
    (hG9 : 9 ≤ (extremePoints ℝ (G : Set E)).ncard) (hu : charge (G : Set E) = 1)
    {F : {F : Face X // F.rank = 5}}
    (hD : CombEquiv (F.val : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    ∃ F' : {F : Face X // F.rank = 5}, (Quotient.mk _ F' : AntipodalPairs X 5) = Quotient.mk _ F ∧
      (F'.val : Set E) ≠ G ∧ CombEquiv (F'.val : Set E) (simplexModel 2 ×ˢ simplexModel 2) ∧
      ∃ R : Face X, R.rank = 4 ∧ (R : Set E) = (F'.val : Set E) ∩ G := by
  have hFp : PolytopeSet (F.val : Set E) := F.val.isFaceOf.polytopeSet hX
  have h4F : finrank ℝ (vectorSpan ℝ (F.val : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F.val (k := 4) F.property
  obtain ⟨-, -, hu0, -⟩ := hD.signature_typeD hFp h4F
  have hGF : (G : Set E) ≠ F.val := fun h ↦ by rw [h] at hu; omega
  have hGF' : (G : Set E) ≠ -(F.val : Set E) := fun h ↦ by rw [h, charge_neg] at hu; omega
  obtain ⟨R, hR, hRe | hRe⟩ :=
      hc.exists_ridge_eq_inter_of_combEquiv_D hX hfull h5 h20 F.property hD hG
    hGF hGF' (Or.inl hG9)
  · exact ⟨F, rfl, fun h ↦ hGF h.symm, hD, R, hR, hRe⟩
  · let F' : {F : Face X // F.rank = 5} :=
      ⟨⟨-(F.val : Set E), hc.isFaceOf_neg F.val.isFaceOf⟩,
        (Face.rank_eq_of_coe_eq_neg (F := F.val) rfl).trans F.property⟩
    refine ⟨F', Quotient.sound (Or.inr (neg_neg _).symm), fun h ↦ hGF' h.symm, combEquiv_neg hD,
      ⟨-(R : Set E), hc.isFaceOf_neg R.isFaceOf⟩, ?_, ?_⟩
    · exact (Face.rank_eq_of_coe_eq_neg (F := R) rfl).trans hR
    · change -(R : Set E) = -(F.val : Set E) ∩ G
      rw [hRe]
      ext x
      simp [Set.mem_neg]

/-- **Twenty twenty E2 D (b)**: if `f₀(X) ≤ 20` and some facet has `(v, u) = (4, 1)`, then
`X` has at most two `D` nodes. -/
theorem ncard_typeD_le_two_of_E2 {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {G : Face X} (hG : G.rank = 5)
    (hv : vertexSurplus (G : Set E) = 4) (hu : charge (G : Set E) = 1) :
    ({π : AntipodalPairs X 5 | IsTypeDPair π}.ncard : ℤ) ≤ 2 := by
  classical
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 4) hG
  have hG9 : 9 ≤ (extremePoints ℝ (G : Set E)).ncard := by
    simp only [vertexSurplus] at hv
    omega
  have hX5 : finrank ℝ (vectorSpan ℝ X) = 3 + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have h2 := hGp.natCard_prism_facets_of_E2 h4 hv hu
  have hfin : Finite {K : Face (G : Set E) // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} :=
    Nat.finite_of_card_ne_zero (by omega)
  -- each `D` node gives a prism facet of `G`
  have key : ∀ π : {π : AntipodalPairs X 5 // IsTypeDPair π},
      ∃ (K : {K : Face (G : Set E) // K.rank = 4 ∧
          CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)})
        (F' : {F : Face X // F.rank = 5}),
        (Quotient.mk _ F' : AntipodalPairs X 5) = π.val ∧ (F'.val : Set E) ≠ G ∧
          (K.val : Set E) = (F'.val : Set E) ∩ G := by
    rintro ⟨π, F, rfl, hD⟩
    obtain ⟨F', hF'F, hF'G, hF'D, R, hR, hRe⟩ :=
      exists_rep_ridge_of_typeD hX hfull hc h5 h20 hG hG9 hu hD
    obtain ⟨K, hK, hKD, hKe⟩ := exists_prism_facet_of_inter hX hF'D hR hRe
    exact ⟨⟨K, hK, hKD⟩, F', hF'F, hF'G, hKe⟩
  choose φ F' hF'π hF'G hφ using key
  -- the map is injective: a ridge lies in exactly two facets, one of which is `G`
  have hinj : Function.Injective φ := by
    intro π₁ π₂ h
    let R₀ : Face X := G.ofFace (φ π₁).val
    have hR₀ : R₀.rank = 3 + 1 := (φ π₁).property.1
    have hR₀G : R₀ ≤ G := (φ π₁).val.isFaceOf.isExtreme.subset
    have hR₀F : ∀ π : {π : AntipodalPairs X 5 // IsTypeDPair π}, φ π = φ π₁ →
        R₀ ≤ (F' π).val := fun π hπ x hx ↦ by
      have hx' : x ∈ ((φ π).val : Set E) := by rw [hπ]; exact hx
      rw [hφ π] at hx'
      exact hx'.1
    have hcard := hX.natCard_facets_ge_ridge hX5 R₀ hR₀
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (⟨G, hR₀G, hG.trans (by norm_num)⟩ :
      {F : Face X // R₀ ≤ F ∧ F.rank = 3 + 2})).1 hcard
    have hne : ∀ (π : {π : AntipodalPairs X 5 // IsTypeDPair π}) (hπ : φ π = φ π₁),
        (⟨(F' π).val, hR₀F π hπ, (F' π).property⟩ : {F : Face X // R₀ ≤ F ∧ F.rank = 3 + 2}) ≠
          ⟨G, hR₀G, hG.trans (by norm_num)⟩ := fun π hπ h ↦
      hF'G π (congrArg (fun K : {F : Face X // R₀ ≤ F ∧ F.rank = 3 + 2} ↦ (K.val : Set E)) h)
    have h12 := (hy _ (hne π₁ rfl)).trans (hy _ (hne π₂ h.symm)).symm
    have hF : (F' π₁).val = (F' π₂).val :=
      congrArg (fun K : {F : Face X // R₀ ≤ F ∧ F.rank = 3 + 2} ↦ K.val) h12
    exact Subtype.ext (by rw [← hF'π π₁, ← hF'π π₂, Subtype.ext hF])
  have hle := Nat.card_le_card_of_injective φ hinj
  have hS : Nat.card {π : AntipodalPairs X 5 // IsTypeDPair π} =
      {π : AntipodalPairs X 5 | IsTypeDPair π}.ncard :=
    Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsTypeDPair π}
  rw [h2] at hle
  omega

end CentralAt

end KalaiD5
