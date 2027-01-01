/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowEighteenTwentyTwo
public import LeanPool.KalaiD5.LocalGeometry.ChargedDeficits

/-!
# Charged-deficit equalities for the facets of a shore

* `CentralAt.charged_deficit_equalities`: every facet `F` of a shore `X` with at most
  eighteen vertices has at most nine vertices (`2 f₀(F) ≤ f₀(X)`,
  `CentralAt.two_mul_ncard_facet_le`)
  and dimension `4` (`CentralAt.polytopeSet_facet`), so the local equalities (a) and (b) of
  `PolytopeSet.charged_deficit_of_vertexSurplus_eq_charge_add_one`,
  `PolytopeSet.charged_deficit_of_vertexSurplus_eq_charge` and
  `PolytopeSet.two_le_charge_sub_one_sub_toricG2_of_upgrade` apply to `F`. Neither `f₁(X) ≤ 62`
  nor reducedness is a hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- (c) C's setting: every charged facet of a shore with at most eighteen vertices. -/
theorem charged_deficit_equalities (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard ≤ 18)
    {F : Face X} (hF : F.rank = 5) (hu : 0 < charge (F : Set E)) :
    (vertexSurplus (F : Set E) = charge (F : Set E) + 1 →
      facetSurplus (F : Set E) = charge (F : Set E) ∧ toricG2 (F : Set E) ≤ 1 ∧
        (charge (F : Set E) - 1 - toricG2 (F : Set E) = 0 ↔
          (charge (F : Set E) = 1 ∧ toricG2 (F : Set E) = 0) ∨
            (charge (F : Set E) = 2 ∧ toricG2 (F : Set E) = 1))) ∧
    (vertexSurplus (F : Set E) = charge (F : Set E) →
      facetSurplus (F : Set E) ≤ charge (F : Set E) + 1 ∧
        (facetSurplus (F : Set E) = charge (F : Set E) + 1 → toricG2 (F : Set E) ≤ 1 →
          2 ≤ charge (F : Set E) - 1 - toricG2 (F : Set E))) := by
  have h2 : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    two_mul_ncard_facet_le hX hfull hc h5 ⟨F, hF⟩
  obtain ⟨hFP, h4⟩ : PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    polytopeSet_facet hX ⟨F, hF⟩
  have h9 : vertexSurplus (F : Set E) ≤ 4 := by simp only [vertexSurplus]; omega
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨he, hg1, -, hl⟩ :=
      hFP.charged_deficit_of_vertexSurplus_eq_charge_add_one h4 h9 hu hv
    exact ⟨he, hg1, hl⟩
  · exact ⟨(hFP.charged_deficit_of_vertexSurplus_eq_charge h4 h9 hu hv).1,
      fun he hg ↦ hFP.two_le_charge_sub_one_sub_toricG2_of_upgrade h4 h9 hu hv he hg⟩

end CentralAt

end KalaiD5
