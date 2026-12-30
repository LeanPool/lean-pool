/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.CommonSquares
public import LeanPool.KalaiD5.Endpoints.SourceGeometry
public import LeanPool.KalaiD5.Endpoints.SourceNontriangular

/-!
# Nontriangular orbits and the defect

Notation: `N F` is `Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ f₀ C = 4 ∧ facetMult X C ≠ 3}`,
the number of nontriangular squares of the facet `F` (`CentralAt.three_le_natCard_nontriangular`).

* `CentralAt.four_le_orbitFacetMult_of_mem_commonSquares` (a): a square orbit contained in two
  different source pairs is nontriangular, `4 ≤ q_σ`.
* `CentralAt.ncard_nontriangularSquareIn` (b): the nontriangular square orbits contained in the
  pair of `F` are counted by `N F`; this needs neither `f₀(X) = 18` nor a type.
* `CentralAt.two_mul_ncard_le_polygonDefect` (c): `2 |𝒯| ≤ V` for a set `𝒯` of nontriangular
  square orbits.
* `CentralAt.two_mul_natCard_nontriangular_add_le` (d): `2 (N F + N G - c) ≤ V`, where `c` is
  the number of common square orbits of the pairs of `F` and `G`.

Proof: (a) lifts the common square into two facets `F ≠ G` and applies
`CentralAt.eq_of_combEquiv_of_facetMult_eq_three`, since `q = 3` would make the source through the
square unique. (b) is `C ↦ {C, -C}`, injective since `F ∩ -F = ∅`. (c) is
`CentralAt.two_mul_finsum_le_polygonDefect` with `q_σ - 3 ≥ 1`. (d) applies (c) to the union of the
two orbit sets of (b), which has `N F + N G - |intersection|` members, and the intersection lies in
`commonSquares`. No hypothesis supplies a count.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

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

/-- The antipodal pairs of faces of rank `k` of a polytope are finitely many. -/
private theorem finite_antipodalPairs (hX : PolytopeSet X) (k : ℕ) :
    Finite (AntipodalPairs X k) := by
  have := hX.finite_face
  exact Quotient.finite _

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

/-- A square orbit contained in two source pairs has a common lift, contained in a facet of each
pair (the second facet is replaced by its negative if necessary). -/
private theorem exists_common_lift (hc : CentralAt 0 X) {π π' : AntipodalPairs X 5}
    {σ : AntipodalPairs X 3} (h : σ ∈ commonSquares π π') :
    ∃ F G : {F : Face X // F.rank = 5}, Quotient.mk _ F = π ∧ Quotient.mk _ G = π' ∧
      ∃ C : {C : Face X // C.rank = 3}, Quotient.mk _ C = σ ∧
        (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧ C.val ≤ F.val ∧ C.val ≤ G.val := by
  obtain ⟨⟨C₁, F₁, hC₁, hF₁, h4, hle₁⟩, ⟨C₂, F₂, hC₂, hF₂, -, hle₂⟩⟩ := h
  rcases coe_eq_or_eq_neg (hC₁.trans hC₂.symm) with h | h
  · exact ⟨F₁, F₂, hF₁, hF₂, C₁, hC₁, h4, hle₁, fun x hx ↦ hle₂ (show x ∈ (C₂.val : Set E) by
      rw [← h]; exact hx)⟩
  · refine ⟨F₁, negRk hc F₂, hF₁, (mk_negRk hc F₂).trans hF₂, C₁, hC₁, h4, hle₁, ?_⟩
    change (C₁.val : Set E) ⊆ -(F₂.val : Set E)
    rw [h]
    exact Set.neg_subset_neg.2 hle₂

/-- `3 ≤ q_σ` for every square orbit (in dimension five, for a polytope centred at `0`). -/
private theorem three_le_facetMult [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim
    X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (C : {C : Face X // C.rank = 3}) : 3 ≤ facetMult X (C.val : Set E) := by
  have hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
    simpa using hc.core_zero hX hfull
  rw [facetMult_coe]
  exact hX.three_le_natCard_facets_ge_twoFace h5 hcore C.val C.property

/-- **Nontriangular orbits (a)**: a square orbit contained in two different source pairs is
nontriangular. Lift the orbit to squares `C ≤ F` and `C ≤ G` with `{F, -F} = π` and
`{G, -G} = π'`; both facets are sources, and `q_C = 3` would force `G = F`
(`CentralAt.eq_of_combEquiv_of_facetMult_eq_three`). -/
theorem four_le_orbitFacetMult_of_mem_commonSquares [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπ' : IsSourcePair π') (hne : π ≠ π') {σ : AntipodalPairs X 3}
    (hσ : σ ∈ commonSquares π π') : 4 ≤ orbitFacetMult σ := by
  obtain ⟨F, G, rfl, rfl, C, rfl, hC4, hCF, hCG⟩ := exists_common_lift hc hσ
  rw [orbitFacetMult_mk hc]
  by_contra hlt
  have hq : facetMult X (C.val : Set E) = 3 := by
    have := three_le_facetMult hX hfull hc h5 C
    omega
  refine hne (congrArg (Quotient.mk _) (Subtype.ext ?_))
  exact (eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F.property
    ((isSourcePair_mk_iff F).1 hπ) C.property hC4 hCF hq G.property hCG
        ((isSourcePair_mk_iff G).1 hπ')).symm

/-- **Nontriangular orbits (b)**: the nontriangular square orbits contained in the pair of
the facet `F` are counted by `N F`. `C ↦ {C, -C}` is a bijection from the nontriangular squares of
`F` onto them: an orbit contained in `{F, -F}` has a lift in `F`, and two squares of `F` are not
antipodal since `F ∩ -F = ∅`. Neither `f₀(X) = 18` nor a type of `F` is used. -/
theorem ncard_nontriangularSquareIn [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) :
    {σ : AntipodalPairs X 3 | SquareIn σ (Quotient.mk _ ⟨F, hF⟩) ∧ 4 ≤ orbitFacetMult σ}.ncard =
      Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3} := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_eq_of_bijective
    (fun C ↦ ⟨Quotient.mk (antipodalSetoid X 3) ⟨C.val, C.property.1⟩,
      ⟨⟨C.val, C.property.1⟩, ⟨F, hF⟩, rfl, rfl, C.property.2.2.1,
          C.property.2.1⟩, ?_⟩) ⟨fun C C' h ↦ ?_, ?_⟩
  · rw [orbitFacetMult_mk hc]
    change 4 ≤ facetMult X (C.val : Set E)
    have h3 : 3 ≤ facetMult X (C.val : Set E) := three_le_facetMult hX hfull hc h5 ⟨C.val,
        C.property.1⟩
    have hne : facetMult X (C.val : Set E) ≠ 3 := C.property.2.2.2
    omega
  · rcases coe_eq_or_eq_neg (congrArg Subtype.val h) with h' | h'
    · exact Subtype.ext (SetLike.coe_injective h')
    · exfalso
      obtain ⟨x, hx⟩ := C'.val.nonempty_of_rank_eq_add_one C'.property.1
      have hx' : x ∈ (F : Set E) ∩ -(F : Set E) :=
        ⟨C'.property.2.1 hx, C.property.2.1 (show -x ∈ (C.val : Set E) by
          rw [show (C.val : Set E) = -(C'.val : Set E) from h']; simpa using hx)⟩
      exact (hc.inter_neg_eq_empty F.isFaceOf hFX).subset hx'
  · rintro ⟨σ, hσ, h4⟩
    obtain ⟨D, rfl, hD4, hDF⟩ := exists_lift hc (H := ⟨F, hF⟩) hσ
    rw [orbitFacetMult_mk hc] at h4
    exact ⟨⟨D.val, D.property, hDF, hD4, by omega⟩, rfl⟩

/-- **Nontriangular orbits (c)**: if `𝒯` is a set of nontriangular square orbits, then
`V ≥ 2 |𝒯|`. By `CentralAt.two_mul_finsum_le_polygonDefect`, `V ≥ 2 ∑_{σ ∈ 𝒯} (q_σ - 3)`, and every
term is at least `1`. -/
theorem two_mul_ncard_le_polygonDefect [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (𝒯 : Set (AntipodalPairs X 3))
    (h𝒯 : ∀ σ ∈ 𝒯, (∃ C, Quotient.mk _ C = σ ∧ (extremePoints ℝ (C.val : Set E)).ncard = 4) ∧
      4 ≤ orbitFacetMult σ) :
    2 * (𝒯.ncard : ℤ) ≤ polygonDefect X := by
  classical
  have := finite_antipodalPairs hX 3
  have := Fintype.ofFinite (AntipodalPairs X 3)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (two_mul_finsum_le_polygonDefect hX hfull hc h5 𝒯 fun σ hσ ↦ (h𝒯 σ hσ).1).2
  rw [finsum_mem_eq_toFinset_sum, Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones]
  push_cast
  exact Finset.sum_le_sum fun σ hσ ↦ by
    have := (h𝒯 σ (Set.mem_toFinset.1 hσ)).2
    omega

/-- **Nontriangular orbits (d)**: for facets `F, G`, `V ≥ 2 (N F + N G - c)`, where `c` is
the number of square orbits contained in both pairs. Apply (c) to the union of the two orbit sets
of (b); their intersection lies in `commonSquares`
(`Set.ncard_union_add_ncard_inter`). -/
theorem two_mul_natCard_nontriangular_add_le [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F G : Face X}
    (hF : F.rank = 5) (hG : G.rank = 5) :
    2 * ((Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3} : ℤ) +
      Nat.card {C : Face X // C.rank = 3 ∧ C ≤ G ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3} -
      (commonSquares (Quotient.mk _ ⟨F, hF⟩ : AntipodalPairs X 5)
        (Quotient.mk _ ⟨G, hG⟩ : AntipodalPairs X 5)).ncard) ≤ polygonDefect X := by
  have := finite_antipodalPairs hX 3
  set SF : Set (AntipodalPairs X 3) :=
    {σ | SquareIn σ (Quotient.mk _ ⟨F, hF⟩) ∧ 4 ≤ orbitFacetMult σ} with hSF
  set SG : Set (AntipodalPairs X 3) :=
    {σ | SquareIn σ (Quotient.mk _ ⟨G, hG⟩) ∧ 4 ≤ orbitFacetMult σ} with hSG
  have hF' := ncard_nontriangularSquareIn hX hfull hc h5 hF
  have hG' := ncard_nontriangularSquareIn hX hfull hc h5 hG
  have hu := Set.ncard_union_add_ncard_inter SF SG (Set.toFinite _) (Set.toFinite _)
  have hi : (SF ∩ SG).ncard ≤
      (commonSquares (Quotient.mk _ ⟨F, hF⟩ : AntipodalPairs X 5)
        (Quotient.mk _ ⟨G, hG⟩ : AntipodalPairs X 5)).ncard :=
    Set.ncard_le_ncard (fun σ hσ ↦ ⟨hσ.1.1, hσ.2.1⟩) (Set.toFinite _)
  have h := two_mul_ncard_le_polygonDefect hX hfull hc h5 (SF ∪ SG) (by
    rintro σ (hσ | hσ)
    · obtain ⟨C, F', rfl, -, h4, -⟩ := hσ.1
      exact ⟨⟨C, rfl, h4⟩, hσ.2⟩
    · obtain ⟨C, F', rfl, -, h4, -⟩ := hσ.1
      exact ⟨⟨C, rfl, h4⟩, hσ.2⟩)
  rw [hF'] at hu
  rw [hG'] at hu
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h
  omega

end CentralAt

end KalaiD5
