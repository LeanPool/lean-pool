/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceSignCounts

/-!
# Sign counts at a source, continued: the polygon-defect bound and `K₄` selection

Continues `KalaiD5.Endpoints.SourceSignCounts`, with its notation: `T` is the number of squares of
the source `F` with triangular links, `n₊ = sourceSignCount F w` and `n₋ = sourceSignCount F (-w)`.

* (c) `CentralAt.two_mul_natCard_nontriangular_le` (any facet; no `f₀ X = 18`, no type `A`) and C's
  form `CentralAt.two_mul_six_sub_le_polygonDefect`.
* (d) `CentralAt.selectsK4_iff`, `CentralAt.selectsK4_of_polygonDefect_lt_six`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- The squares of a source with triangular links and those with nontriangular links make up its six
squares. -/
private theorem natCard_triangular_add_natCard_nontriangular (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) = 3} +
      Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3} = 6 := by
  have := hX.finite_face
  set T := {C : Face X | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    facetMult X (C : Set E) = 3}
  set N := {C : Face X | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    facetMult X (C : Set E) ≠ 3}
  set S := {C : Face X | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have e₁ : Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) = 3} = T.ncard :=
    Nat.card_coe_set_eq T
  have e₂ : Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) ≠ 3} = N.ncard :=
    Nat.card_coe_set_eq N
  have e₃ : S.ncard = 6 := (Nat.card_coe_set_eq S).symm.trans (hX.natCard_squares_of_typeA hA)
  have hdisjoint : Disjoint T N := disjoint_left.2 fun _ hC hC' ↦ hC'.2.2.2 hC.2.2.2
  rw [e₁, e₂, ← ncard_union_eq hdisjoint, ← e₃]
  congr 1
  ext C
  simp only [T, N, S, mem_union, mem_ofPred_eq]
  tauto

/-- **Source signs (c)**: a source selects a `K₄` iff all six of its squares have triangular
links. -/
private theorem selectsK4_iff_natCard (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    SelectsK4 F ↔ Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) = 3} = 6 := by
  have := hX.finite_face
  set T := {C : Face X | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
    facetMult X (C : Set E) = 3}
  set S := {C : Face X | C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have e₁ : Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) = 3} = T.ncard :=
    Nat.card_coe_set_eq T
  have e₃ : S.ncard = 6 := (Nat.card_coe_set_eq S).symm.trans (hX.natCard_squares_of_typeA hA)
  have hTS : T ⊆ S := fun C hC ↦ ⟨hC.1, hC.2.1, hC.2.2.1⟩
  rw [e₁, ← e₃]
  constructor
  · intro h
    congr 1
    exact hTS.antisymm fun C ⟨hC, hCF, hC4⟩ ↦ ⟨hC, hCF, hC4, h C hC hC4 hCF⟩
  · intro h C hC hC4 hCF
    have hC' : C ∈ T := by
      rw [eq_of_subset_of_ncard_le hTS h.ge (toFinite _)]
      exact ⟨hC, hCF, hC4⟩
    exact hC'.2.2.2

namespace CentralAt

/-! ### Source signs (c) -/

/-- **Source signs (c)**: twice the number of squares of a facet `F` with nontriangular links
is at most the polygon defect `V`. Distinct squares of `F` lie in distinct square orbits, since
`F ∩ -F = ∅`; each such orbit has `q_σ ≥ 4` (`q_σ ≥ 3` always, by
`PolytopeSet.three_le_natCard_facets_ge_twoFace`), and `2 ∑_σ (q_σ - 3) ≤ V`
(`CentralAt.two_mul_finsum_le_polygonDefect`). Neither `f₀ X = 18` nor the type of `F` is used, so
the hypothesis `hA` is not needed. -/
theorem two_mul_natCard_nontriangular_le [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) :
    2 * (Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) ≠ 3} : ℤ) ≤
      polygonDefect X := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  have hFX : (F : Set E) ≠ X := by
    have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
      rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
    exact F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  -- the nontriangular squares of `F`, as faces of rank `3`
  set N : Set {C : Face X // C.rank = 3} := {C | C.val ≤ F ∧
    (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧ facetMult X (C.val : Set E) ≠ 3}
  have hN : Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) ≠ 3} = N.ncard :=
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm).trans
      (Nat.card_coe_set_eq N)
  -- distinct squares of `F` lie in distinct orbits
  let orb : {C : Face X // C.rank = 3} → AntipodalPairs X 3 := Quotient.mk _
  have hinj : InjOn orb N := by
    intro C hC C' hC' h
    rcases Quotient.exact h with h' | h'
    · exact Subtype.ext (SetLike.coe_injective h'.symm)
    · obtain ⟨x, hx⟩ := C.val.nonempty_of_rank_eq_add_one C.property
      have hx' : -x ∈ (C'.val : Set E) := by rw [h']; exact neg_mem_neg.2 hx
      exact absurd (hc.eq_of_mem_of_neg_mem F.isFaceOf (hC.1 hx) (hC'.1 hx')) hFX
  obtain ⟨-, hV⟩ := two_mul_finsum_le_polygonDefect hX hfull hc h5 (orb '' N)
    (by rintro _ ⟨C, hC, rfl⟩; exact ⟨C, rfl, hC.2.1⟩)
  rw [finsum_mem_image hinj] at hV
  -- each nontriangular square contributes at least `1`
  have hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
    simpa using hc.core_zero hX hfull
  have h1 : (N.ncard : ℤ) ≤ ∑ᶠ C ∈ N, ((orbitFacetMult (orb C) : ℤ) - 3) := by
    rw [finsum_mem_eq_toFinset_sum, ncard_eq_toFinset_card']
    have := Finset.card_nsmul_le_sum N.toFinset
      (fun C ↦ ((orbitFacetMult (orb C) : ℤ) - 3)) 1 fun C hC ↦ by
        rw [mem_toFinset] at hC
        have h3 := hX.three_le_natCard_facets_ge_twoFace h5 hcore C.val C.property
        rw [← facetMult_coe] at h3
        have := hC.2.2
        rw [orbitFacetMult_mk hc]
        omega
    simpa using this
  rw [hN]
  linarith

/-- **Source signs (c)**, C's form: `2 (6 - C(n₊, 2) - C(n₋, 2)) ≤ V`. The source has six
squares (`PolytopeSet.natCard_squares_of_typeA`), of which `T = C(n₊, 2) + C(n₋, 2)` have triangular
links (`CentralAt.natCard_triangularSquares`), and twice the number of the others is at most `V`
(`CentralAt.two_mul_natCard_nontriangular_le`). -/
theorem two_mul_six_sub_le_polygonDefect (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    {w : E} (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) :
    2 * (6 - (((sourceSignCount F w).choose 2 + (sourceSignCount F (-w)).choose 2 : ℕ) : ℤ)) ≤
      polygonDefect X := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hN := two_mul_natCard_nontriangular_le hX hfull hc h5 hF
  have hsum := natCard_triangular_add_natCard_nontriangular hX hA
  rw [← (natCard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF').1]
  omega

/-! ### Source signs (d) -/

/-- **Source signs (d)**: a source `F` selects a `K₄` iff `n₊ = 4` or `n₋ = 4`. It selects a
`K₄` iff all six squares have triangular links, i.e. `T = C(n₊, 2) + C(n₋, 2) = 6`
(`CentralAt.natCard_triangularSquares`), and with `n₊ + n₋ ≤ 4` this happens only for
`(n₊, n₋) ∈ {(4, 0), (0, 4)}`. -/
theorem selectsK4_iff (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) :
    SelectsK4 F ↔ sourceSignCount F w = 4 ∨ sourceSignCount F (-w) = 4 := by
  obtain ⟨hT, hle⟩ := natCard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF'
  rw [selectsK4_iff_natCard hX hA, hT]
  generalize sourceSignCount F w = a at hle ⊢
  generalize sourceSignCount F (-w) = b at hle ⊢
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> revert hle <;> decide

/-- **Source signs (d)**: if `V < 6`, every source selects a `K₄`: by (c),
`2 (6 - T) ≤ V < 6`, so `T ≥ 4`, and `T = 6` by (b). The omitted pair is obtained inside
(`CentralAt.exists_omittedPair_of_source`). -/
theorem selectsK4_of_polygonDefect_lt_six (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hV : polygonDefect X < 6) : SelectsK4 F := by
  obtain ⟨-, w, hw, hwF, hwF', -⟩ := exists_omittedPair_of_source hX hc h18 hA
  have h := two_mul_six_sub_le_polygonDefect hX hfull hc h5 h18 hF hA hw hwF hwF'
  rw [← (natCard_triangularSquares hX hfull hc h5 h18 hF hA hw hwF hwF').1] at h
  have hmem := natCard_triangularSquares_mem hX hfull hc h5 h18 hF hA hw hwF hwF'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [selectsK4_iff_natCard hX hA]
  omega

end CentralAt

end KalaiD5
