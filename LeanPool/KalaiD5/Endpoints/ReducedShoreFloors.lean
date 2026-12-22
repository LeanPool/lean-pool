/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.ReducedShore
public import LeanPool.KalaiD5.LocalGeometry.NineVertexAttachment
public import LeanPool.KalaiD5.LocalGeometry.SaturatedPrism
public import LeanPool.KalaiD5.Recognition.FullProductEdges
public import LeanPool.KalaiD5.Recognition.StackedPrism.Full

/-!
# Floors of the four excluded facet types on an eighteen-vertex shore

Let `X` be a full-dimensional polytope centred at `0` in a five-dimensional space with
`f₀(X) = 18`, and `F` a facet of `X`. If `F` has one of the four types excluded by
`IsReducedShore`, then `X` has many edges and many faces:

* `CentralAt.seventy_two_le_fv_two_of_typeD_of_eighteen`: type `D = Δ₂ × Δ₂` gives `f₁ ≥ 72`.
* `CentralAt.floors_of_signature_E2`: signature `E₂` gives `f₁ ≥ 66` and `s ≥ 243`.
* `CentralAt.floors_of_signature_prismCore`: the prism-core signature gives `f₁ ≥ 68`, `s ≥ 258`.
* `CentralAt.floors_of_signature_H6`: signature `H₆` gives `f₁ ≥ 68` and `s ≥ 269`.

In the last three, `v = 4` gives `f₀(F) = 9 = f₀(X) / 2`, so `F` is full
(`isFullFacet_of_two_mul_ncard_extremePoints_eq`); the stacked-prism lemmas of
`KalaiD5/Recognition/StackedPrism/Full.lean` then give the floors. Consequently a shore with
`s ≤ 239` or excess `< 42` is reduced (`isReducedShore_of_faceCount_le`,
`isReducedShore_of_excess_lt`). No hypothesis supplies a count.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- A facet of rank `5` of an eighteen-vertex shore with nine vertices is full. -/
private theorem isFullFacet_of_ncard_eq_nine [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (h9 : (extremePoints ℝ (F : Set E)).ncard = 9) : IsFullFacet F :=
  isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5]) (by omega)

/-- **Reduced type floors (a)**: on a full-dimensional polytope centred at `0`
in a five-dimensional space with `18` vertices, a facet of type `D = Δ₂ × Δ₂` forces `f₁ ≥ 72`.
The facet has nine vertices (`CombEquiv.signature_typeD`), hence is full. -/
theorem seventy_two_le_fv_two_of_typeD_of_eighteen [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) : 72 ≤ fv X 2 := by
  obtain ⟨h9, -⟩ := hD.signature_typeD (F.isFaceOf.polytopeSet hX)
    (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF)
  exact hc.seventy_two_le_fv_two_of_typeD hX hfull
    (isFullFacet_of_ncard_eq_nine hX hfull hc h5 h18 hF h9) hD

/-- **Reduced type floors (b)**: on an eighteen-vertex
shore, a facet of signature `E₂ = (4, 1, 1, 2, 0)` forces `f₁ ≥ 66` and `s ≥ 243`. The facet has
nine vertices, so it is full; `exists_stackedPrism_polar_of_E2` makes it of type `F₂°`, and the
stacked-prism lemmas at `h = 2` give `f₅ ≥ 14`, `f₁ ≥ 66` and `2s ≥ 412 - 24 + 7·14`. -/
theorem floors_of_signature_E2 [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hsig : vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 1 ∧
      flagDefect (F : Set E) = 1 ∧ facetSurplus (F : Set E) = 2 ∧ toricG2 (F : Set E) = 0) :
    66 ≤ fv X 2 ∧ 243 ≤ faceCount X := by
  obtain ⟨hv, hu, -⟩ := hsig
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard = 9 := by simp only [vertexSurplus] at hv; omega
  have hfullF := isFullFacet_of_ncard_eq_nine hX hfull hc h5 h18 hF h9
  obtain ⟨Y, hY, h0, hFY, Y', G, w, hs, hM⟩ :=
    PolytopeSet.exists_stackedPrism_polar_of_E2 (F.isFaceOf.polytopeSet hX) h4 hv hu
  have hT : ∃ (Y₁ G₁ : Set (Dual ℝ (vectorSpan ℝ (F : Set E)))) (w₁ : Dual ℝ (vectorSpan ℝ
      (F : Set E))), IsStacking Y Y₁ G₁ w₁ ∧
        CombEquiv Y₁ (pyrModel 2 (simplexModel (3 - 2) ×ˢ simplexModel 1)) := ⟨Y', G, w, hs, hM⟩
  have h1 := hc.le_fv_two_of_isFullFacet_polar_stackedPrism hX hfull hfullF (h := 2) le_rfl hY
    h0 hT hFY
  have h2 := hc.le_two_mul_faceCount_of_isFullFacet_polar_stackedPrism hX hfull hfullF (h := 2)
    le_rfl hY h0 hT hFY
  have h3 := hc.le_fv_five_of_combEquiv_polar_stackedPrism hX hfull (hF.trans h5.symm) (h := 2)
    le_rfl hY h0 hT hFY
  push_cast at h1 h2 h3
  omega

/-- **Reduced type floors (c)**: on an eighteen-vertex shore, a facet of the
prism-core signature `(4, 2, 3, 3, 0)` forces `f₁ ≥ 68` and `s ≥ 258`. As for `E₂`, with
`exists_stackedPrism_polar_of_prismCore` and `h = 1`: `f₅ ≥ 16`, `2s ≥ 412 - 8 + 7·16`. -/
theorem floors_of_signature_prismCore [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hsig : vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 2 ∧
      flagDefect (F : Set E) = 3 ∧ facetSurplus (F : Set E) = 3 ∧ toricG2 (F : Set E) = 0) :
    68 ≤ fv X 2 ∧ 258 ≤ faceCount X := by
  obtain ⟨hv, hu, -, he, -⟩ := hsig
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard = 9 := by simp only [vertexSurplus] at hv; omega
  have hfullF := isFullFacet_of_ncard_eq_nine hX hfull hc h5 h18 hF h9
  obtain ⟨Y, hY, h0, hFY, Y', G, w, hs, hM⟩ :=
    PolytopeSet.exists_stackedPrism_polar_of_prismCore (F.isFaceOf.polytopeSet hX) h4 hv hu he
  have hT : ∃ (Y₁ G₁ : Set (Dual ℝ (vectorSpan ℝ (F : Set E)))) (w₁ : Dual ℝ (vectorSpan ℝ
      (F : Set E))), IsStacking Y Y₁ G₁ w₁ ∧
        CombEquiv Y₁ (pyrModel 1 (simplexModel (3 - 1) ×ˢ simplexModel 1)) := ⟨Y', G, w, hs, hM⟩
  have h1 := hc.le_fv_two_of_isFullFacet_polar_stackedPrism hX hfull hfullF (h := 1) (by norm_num)
    hY h0 hT hFY
  have h2 := hc.le_two_mul_faceCount_of_isFullFacet_polar_stackedPrism hX hfull hfullF (h := 1)
    (by norm_num) hY h0 hT hFY
  have h3 := hc.le_fv_five_of_combEquiv_polar_stackedPrism hX hfull (hF.trans h5.symm) (h := 1)
    (by norm_num) hY h0 hT hFY
  push_cast at h1 h2 h3
  omega

/-- **Reduced type floors (d)**: on an eighteen-vertex shore, a facet of
signature `H₆ = (4, 2, 6, 4, 0)` forces `f₁ ≥ 68` and `s ≥ 269`. The facet has nine vertices, so it
is full, and by `PolytopeSet.exists_isStacking_typeA_of_nine` it is a stacking on a polytope of
type `Δ₃ × Δ₁`, which is the type of `pyr⁰(Δ₃ × Δ₁)` (`combEquiv_pyrModel_zero`); the stacked-prism
lemmas at `h = 0` give `f₅ ≥ 18` and `2s ≥ 412 + 7·18`. -/
theorem floors_of_signature_H6 [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hsig : vertexSurplus (F : Set E) = 4 ∧ charge (F : Set E) = 2 ∧
      flagDefect (F : Set E) = 6 ∧ facetSurplus (F : Set E) = 4 ∧ toricG2 (F : Set E) = 0) :
    68 ≤ fv X 2 ∧ 269 ≤ faceCount X := by
  obtain ⟨hv, hu, hz, -⟩ := hsig
  have hFP := F.isFaceOf.polytopeSet hX
  have h4 := F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  have h9 : (extremePoints ℝ (F : Set E)).ncard = 9 := by simp only [vertexSurplus] at hv; omega
  have hfullF := isFullFacet_of_ncard_eq_nine hX hfull hc h5 h18 hF h9
  obtain ⟨Y, G, w, hs, hM⟩ := hFP.exists_isStacking_typeA_of_nine h4 h9 hu hz
  have hT : ∃ (Y₁ G₁ : Set E) (w₁ : E), IsStacking (F : Set E) Y₁ G₁ w₁ ∧
      CombEquiv Y₁ (pyrModel 0 (simplexModel (3 - 0) ×ˢ simplexModel 1)) :=
    ⟨Y, G, w, hs,
      hM.trans (combEquiv_pyrModel_zero
        ((polytopeSet_simplexModel 3).prod (polytopeSet_simplexModel 1))).symm⟩
  have h1 := hc.le_fv_two_of_isFullFacet_stackedPrism hX hfull hfullF (h := 0) (by norm_num) hT
  have h2 := hc.le_two_mul_faceCount_of_isFullFacet_stackedPrism hX hfull hfullF (h := 0)
    (by norm_num) hT
  have h3 := hc.le_fv_five_of_stackedPrism hX hfull (hF.trans h5.symm) (h := 0) (by norm_num) hT
  push_cast at h1 h2 h3
  omega

/-! ### Reducedness -/

/-- **Reduced shore (a)**: an eighteen-vertex shore with `s ≤ 239` is reduced,
since each excluded facet type forces `s ≥ min (267, 243, 258, 269) = 243`. -/
theorem isReducedShore_of_faceCount_le [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (h239 : faceCount X ≤ 239) : IsReducedShore X := by
  intro F hF
  refine ⟨fun hD ↦ ?_, fun hsig ↦ ?_, fun hsig ↦ ?_, fun hsig ↦ ?_⟩
  · have := two_hundred_sixty_seven_le_faceCount_of_typeD hX hfull hc h5 h18 hF hD
    omega
  · have := (floors_of_signature_E2 hX hfull hc h5 h18 hF hsig).2
    omega
  · have := (floors_of_signature_H6 hX hfull hc h5 h18 hF hsig).2
    omega
  · have := (floors_of_signature_prismCore hX hfull hc h5 h18 hF hsig).2
    omega

/-- **Reduced shore (b)**: an eighteen-vertex shore with excess
`x = 2 f₁ - 5 f₀ < 42` is reduced, since each excluded facet type forces `f₁ ≥ 66`, that is
`x ≥ 42`. No face-count hypothesis is used. -/
theorem isReducedShore_of_excess_lt [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) (h42 : excess X < 42) : IsReducedShore X := by
  have h1 : fv X 1 = 18 := by rw [hX.fv_one_eq_ncard_extremePoints, h18]; rfl
  have hx : excess X = 2 * fv X 2 - 5 * fv X 1 := rfl
  intro F hF
  refine ⟨fun hD ↦ ?_, fun hsig ↦ ?_, fun hsig ↦ ?_, fun hsig ↦ ?_⟩
  · have := seventy_two_le_fv_two_of_typeD_of_eighteen hX hfull hc h5 h18 hF hD
    omega
  · have := (floors_of_signature_E2 hX hfull hc h5 h18 hF hsig).1
    omega
  · have := (floors_of_signature_H6 hX hfull hc h5 h18 hF hsig).1
    omega
  · have := (floors_of_signature_prismCore hX hfull hc h5 h18 hF hsig).1
    omega

end CentralAt

end KalaiD5
