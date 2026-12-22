/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SmallFullWeightTypes
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces
public import LeanPool.KalaiD5.LocalGeometry.TypeESignature
public import LeanPool.KalaiD5.LocalGeometry.UpgradePrice

/-!
# The reduced low palette and the excess price

`X` is a polytope of dimension `4` with at most nine vertices, with `v = vertexSurplus X`,
`u = charge X`, `z = flagDefect X`, `e = facetSurplus X`, `g = toricG2 X`, and
`w = 3 e + v - 5 u`. The types are `S = Δ₄`, `A = Δ₃ × Δ₁`, `D = Δ₂ × Δ₂`,
`E = pyr² (Δ₁ × Δ₁)` and `L = pyr¹ (Δ₂ × Δ₁)`, written out as models. `X` is assumed not of type
`D` and without the signatures `E₂ = (4, 1, 1, 2, 0)`, `H₆ = (4, 2, 6, 4, 0)` and prism core
`(4, 2, 3, 3, 0)`, in the order `(v, u, z, e, g)` of `IsReducedShore`.

* (a) `reduced_palette_of_charge_eq_zero`: at `u = 0`, type `S` with `(v, e, g) = (0, 0, 0)` or
  type `A` with `(3, 1, 0)` (`combEquiv_of_charge_eq_zero`, `CombEquiv.signature_simplex`,
  `CombEquiv.signature_typeA`).
* (b) `reduced_palette_of_charge_eq_one`: at `u = 1`, type `E` with `(v, z, e, g) = (1, 1, 1, 0)` or
  type `L` with `(2, 0, 1, 0)`; `v = 4` is the signature `E₂`
  (`signature_of_charge_eq_one_of_nine`), and `combEquiv_typeE_iff` separates `E` from `L`.
* (c) `reduced_palette`: `w ≤ 0` away from `A` and `E`, `w = 6` at `A` and `w = -1` at `E`. At
  `u ≥ 2`, `upgrade_price_cases` gives `w ≤ 0`; there `X` is neither `A` (charge `0`) nor `E`
  (charge `1`, `CombEquiv.squareCost_typeE`).

All counts are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Part (a)**: a four-polytope with at most nine vertices, charge `0` and not of
type `D = Δ₂ × Δ₂` has type `S = Δ₄` and `(v, e, g) = (0, 0, 0)`, or type `A = Δ₃ × Δ₁` and
`(v, e, g) = (3, 1, 0)`. -/
theorem reduced_palette_of_charge_eq_zero (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hD : ¬ CombEquiv X (simplexModel 2 ×ˢ simplexModel 2)) (hu : charge X = 0) :
    (CombEquiv X (simplexModel 4) ∧ vertexSurplus X = 0 ∧ facetSurplus X = 0 ∧
        toricG2 X = 0) ∨
      (CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧ vertexSurplus X = 3 ∧
        facetSurplus X = 1 ∧ toricG2 X = 0) := by
  rcases hX.combEquiv_of_charge_eq_zero h4 hu (by omega) with hS | hA | hD'
  · obtain ⟨-, hv, -, -, he, hg⟩ := CombEquiv.signature_simplex hX h4 hS
    exact Or.inl ⟨hS, hv, he, hg⟩
  · obtain ⟨-, hv, -, -, he, hg⟩ := CombEquiv.signature_typeA hX h4 hA
    exact Or.inr ⟨hA, hv, he, hg⟩
  · exact absurd hD' hD

/-- **Part (b)**: a four-polytope with at most nine vertices, charge `1` and not of
signature `E₂ = (4, 1, 1, 2, 0)` has type `E = pyr² (Δ₁ × Δ₁)` and `(v, z, e, g) = (1, 1, 1, 0)`,
or type `L = pyr¹ (Δ₂ × Δ₁)` and `(v, z, e, g) = (2, 0, 1, 0)`. -/
theorem reduced_palette_of_charge_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hE2 : ¬ (vertexSurplus X = 4 ∧ charge X = 1 ∧ flagDefect X = 1 ∧ facetSurplus X = 2 ∧
      toricG2 X = 0))
    (hu : charge X = 1) :
    (CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) ∧ vertexSurplus X = 1 ∧
        flagDefect X = 1 ∧ facetSurplus X = 1 ∧ toricG2 X = 0) ∨
      (CombEquiv X (pyrModel 1 (simplexModel 2 ×ˢ simplexModel 1)) ∧ vertexSurplus X = 2 ∧
        flagDefect X = 0 ∧ facetSurplus X = 1 ∧ toricG2 X = 0) := by
  have hv9 : vertexSurplus X ≤ 4 := by simp only [vertexSurplus]; omega
  by_cases hv4 : vertexSurplus X = 4
  · obtain ⟨he, hz, hg⟩ := hX.signature_of_charge_eq_one_of_nine h4 hu hv4
    exact absurd ⟨hv4, hu, hz, he, hg⟩ hE2
  have hv3 : vertexSurplus X ≤ 3 := by omega
  obtain ⟨he, hg, ⟨hv, hz⟩ | ⟨hv, hz⟩⟩ := hX.signature_of_charge_eq_one h4 hu hv3
  · exact Or.inl ⟨(hX.combEquiv_typeE_iff h4).2 ⟨hv, he⟩, hv, hz, he, hg⟩
  · have h8 : (extremePoints ℝ X).ncard ≤ 8 := by simp only [vertexSurplus] at hv; omega
    rcases hX.combEquiv_of_charge_eq_one h4 hu h8 with hE | hL
    · have := ((hX.combEquiv_typeE_iff h4).1 hE).1
      omega
    · exact Or.inr ⟨hL, hv, hz, he, hg⟩

/-- **Part (c)**: for a four-polytope with at most nine vertices, not of type
`D = Δ₂ × Δ₂` and without the signatures `E₂`, `H₆` and prism core, the excess price
`w = 3 e + v - 5 u` satisfies `w ≤ 0` unless the type is `A = Δ₃ × Δ₁` (`w = 6`) or
`E = pyr² (Δ₁ × Δ₁)` (`w = -1`); the types `A` and `E` exclude each other. -/
theorem reduced_palette (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h9 : (extremePoints ℝ X).ncard ≤ 9)
    (hD : ¬ CombEquiv X (simplexModel 2 ×ˢ simplexModel 2))
    (hE2 : ¬ (vertexSurplus X = 4 ∧ charge X = 1 ∧ flagDefect X = 1 ∧ facetSurplus X = 2 ∧
      toricG2 X = 0))
    (hH6 : ¬ (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 6 ∧ facetSurplus X = 4 ∧
      toricG2 X = 0))
    (hPC : ¬ (vertexSurplus X = 4 ∧ charge X = 2 ∧ flagDefect X = 3 ∧ facetSurplus X = 3 ∧
      toricG2 X = 0)) :
    (3 * facetSurplus X + vertexSurplus X - 5 * charge X ≤ 0 ∧
        ¬ CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧
        ¬ CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1))) ∨
      (CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧
        ¬ CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) ∧
        3 * facetSurplus X + vertexSurplus X - 5 * charge X = 6) ∨
      (CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) ∧
        ¬ CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) ∧
        3 * facetSurplus X + vertexSurplus X - 5 * charge X = -1) := by
  -- type `A` has charge `0` and `v = 3`; type `E` has charge `1` and `v = 1`
  have hA : CombEquiv X (simplexModel 3 ×ˢ simplexModel 1) →
      charge X = 0 ∧ vertexSurplus X = 3 := fun h ↦
    have hs := CombEquiv.signature_typeA hX h4 h
    ⟨hs.2.2.1, hs.2.1⟩
  have hE : CombEquiv X (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) →
      charge X = 1 ∧ vertexSurplus X = 1 := fun h ↦
    ⟨(CombEquiv.squareCost_typeE hX h4 h).1,((hX.combEquiv_typeE_iff h4).1 h).1⟩
  have hu0 := hX.charge_nonneg_of_finrank_eq_four h4
  rcases (show charge X = 0 ∨ charge X = 1 ∨ 2 ≤ charge X by omega) with hu | hu | hu
  · rcases hX.reduced_palette_of_charge_eq_zero h4 h9 hD hu with
      ⟨-, hv, he, -⟩ | ⟨hA', hv, he, -⟩
    · refine Or.inl ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (hA h).2; omega
      · have := (hE h).1; omega
    · refine Or.inr (Or.inl ⟨hA', fun h ↦ ?_, by omega⟩)
      have := (hE h).1; omega
  · rcases hX.reduced_palette_of_charge_eq_one h4 h9 hE2 hu with
      ⟨hE', -, -, he, -⟩ | ⟨-, hv, -, he, -⟩
    · have hv := (hE hE').2
      refine Or.inr (Or.inr ⟨hE', fun h ↦ ?_, by omega⟩)
      have := (hA h).1; omega
    · refine Or.inl ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (hA h).1; omega
      · have := (hE h).2; omega
  · have hv9 : vertexSurplus X ≤ 4 := by simp only [vertexSurplus]; omega
    rcases hX.upgrade_price_cases h4 hv9 hu with h | h | h
    · refine Or.inl ⟨by omega, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (hA h).1; omega
      · have := (hE h).1; omega
    · exact absurd h hH6
    · exact absurd h hPC

end PolytopeSet

end KalaiD5
