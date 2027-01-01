/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Recognition.FullProductsHanner

/-!
# Residual sides: no full facet of type `Δ₃ × Δ₁` or `Δ₂ × Δ₂`

For a centred full-dimensional polytope `X` with `s(X) ≤ 243`:
* (a) `ResidualSide.not_combEquiv_three_one`: if `X` is a residual side in dimension five, no full
  facet of `X` has type `Δ₃ × Δ₁`. Such a facet forces `243 ≤ s(X)`, so `s(X) = 243`, and then `X`
  is Hanner, which `ResidualSide.not_hanner` excludes.
* (b) `CentralAt.not_combEquiv_two_two_of_faceCount_le`: no full facet of `X` has type
  `Δ₂ × Δ₂`, since such a facet forces `267 ≤ s(X)`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Type `Δ₃ × I`**: a residual side
`X` in dimension five with `s(X) ≤ 243` has no full facet combinatorially equivalent to
`Δ₃ × Δ₁`. -/
theorem ResidualSide.not_combEquiv_three_one {X : Set E} (h : ResidualSide X)
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h243 : faceCount X ≤ 243) :
    ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := by
  intro F hF hT
  have h1 := hc.two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hF hT
  exact h.not_hanner h5 (hc.hanner_of_isFullFacet_combEquiv_three_one hX hfull hF hT (by omega))

/-- **Type `Δ₂ × Δ₂`**: a centred
full-dimensional polytope `X` with `s(X) ≤ 243` has no full facet combinatorially equivalent to
`Δ₂ × Δ₂`. -/
theorem CentralAt.not_combEquiv_two_two_of_faceCount_le {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h243 : faceCount X ≤ 243) :
    ∀ F : Face X, IsFullFacet F → ¬ CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2) := by
  intro F hF hT
  have := hc.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two hX hfull hF hT
  omega

end KalaiD5
