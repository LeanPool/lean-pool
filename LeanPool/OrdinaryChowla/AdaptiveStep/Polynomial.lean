/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.Progressions.Estimates.SquareGradedRelative

/-! # Exact polynomial lift to the refiltered Lie algebra

The graded layer in degree zero may be larger than the chosen subalgebra.
The constant coefficient vanishes by normalization. All other coefficients
therefore lie in the image of the realified inclusion. -/

@[expose] public noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

/-- Real span of layer `j` of the new filtration. -/
abbrev piece (j : ℕ) : Submodule ℝ (ℝ ⊗[ℚ] L) :=
  (F.gradedRefiltrationLayer W j).baseChange ℝ

/-- Inclusion of the refiltered Lie subalgebra into the original algebra. -/
abbrev inc := (F.gradedRefiltrationSubalgebra W).incl

variable (G : NilpotentLieFiltration (F.gradedRefiltrationSubalgebra W) s)

theorem filtered (hG : G = F.gradedRefiltration W) :
    Filtered G F (inc F W).toLinearMap := by
  subst G
  exact fun j _ hx => F.gradedRefiltrationLayer_le W j hx

theorem mem_layer (hG : G = F.gradedRefiltration W) (j : ℕ)
    (x : ℝ ⊗[ℚ] F.gradedRefiltrationSubalgebra W) :
    x ∈ G.realification.layer j ↔ realificationLieHom (inc F W) x ∈ piece F W j := by
  subst G
  change x ∈ ((F.gradedRefiltrationLayer W j).comap
    (inc F W).toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  rfl

/-- The one-variable logarithm of the orbit, viewed as a rational vector polynomial. -/
abbrev coords (b : PolyGroup F.realification) :=
  (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

theorem in_image (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α))
    (α : Unit →₀ ℕ) :
    ∃ y, realificationLieHom (inc F W) y = coefficients (coords F b) α := by
  change coefficients (coords F b) α ∈ realificationLieSubalgebra
    (F.gradedRefiltrationSubalgebra W)
  by_cases h : α = 0
  · rw [h, h₀]
    exact Submodule.zero_mem (piece F W 1)
  have hne : α () ≠ 0 := fun he => h (by apply Finsupp.ext; intro i; cases i; exact he)
  have hpos : 1 ≤ Finsupp.weight wt α := Finsupp.le_weight_of_ne_zero' wt hne
  exact Submodule.baseChange_mono ℝ (F.gradedRefiltrationLayer_antitone W hpos) (hb α)

/-- The inclusion sends the lifted polynomial back to the specified
middle factor as an exact identity in the polynomial group. -/
theorem polynomial_lift (hG : G = F.gradedRefiltration W)
    (b : PolyGroup F.realification) (h₀ : coefficients (coords F b) 0 = 0)
    (hb : ∀ α, coefficients (coords F b) α ∈ piece F W (Finsupp.weight wt α)) :
    ∃ Y : PolyGroup G.realification,
      push G F (inc F W) (filtered F W G hG) Y = b := by
  let f := (realificationLieHom (inc F W)).toLinearMap
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (realificationLieHom_incl_injective _))
  let y := VectorPolynomial.map (g.restrictScalars ℚ) (coords F b)
  have he (α : Unit →₀ ℕ) :
      realificationLieHom (inc F W) (coefficients y α) = coefficients (coords F b) α := by
    rw [show y = VectorPolynomial.map (g.restrictScalars ℚ) (coords F b) from rfl,
      coefficients_map]
    change f (g (coefficients (coords F b) α)) = _
    obtain ⟨u, hu⟩ := in_image F W b h₀ hb α
    rw [← hu]
    exact congrArg f (LinearMap.congr_fun hg u)
  have hy : G.realification.Adapted wt y := by
    apply (G.realification.adapted_iff_coefficients wt y).mpr
    intro α
    rw [mem_layer F W G hG, he]
    exact hb α
  let Y : PolyGroup G.realification := ⟨⟨y, (G.realification.adapted_iff_coefficients wt y).mp hy⟩⟩
  refine ⟨Y, ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff]
  exact he α

end Chowla.AdaptiveStep
