/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealSubquotientEquiv
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedReconstruction

/-! # Polynomial transport across a rational filtered diagram

The linear coefficient transport agrees with the group homomorphism
whenever the rational map preserves brackets. The section of a quotient
only needs to be linear. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)

/-- The linear map takes each layer into the corresponding target layer. -/
def Filtered (A : L →ₗ[ℚ] M) : Prop := ∀ j, ∀ x ∈ F.layer j, A x ∈ G.layer j

theorem Filtered.baseChange {A : L →ₗ[ℚ] M} (h : Filtered F G A) :
    ∀ j, ∀ x ∈ F.realification.layer j, A.baseChange ℝ x ∈ G.realification.layer j := by
  intro j
  change (F.layer j).baseChange ℝ ≤ ((G.layer j).baseChange ℝ).comap (A.baseChange ℝ)
  rw [← realification_comap]
  exact Submodule.baseChange_mono ℝ (show F.layer j ≤ (G.layer j).comap A from fun _ hx => h j _ hx)

/-- Apply the realified linear map to the coordinates of an adapted polynomial. -/
def transport (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification) :
    PolyGroup G.realification :=
  ⟨⟨VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)), by
      intro α
      rw [coefficients_map]
      exact hA.baseChange F G _ _ (g.coord.property α)⟩⟩

theorem transport_coeff (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification)
    (α : Unit →₀ ℕ) :
    coefficients ((transport F G A hA g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      A.baseChange ℝ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) := by
  change coefficients (VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))) α = _
  rw [coefficients_map]
  rfl

/-- Homomorphism on polynomial groups induced by a filtered Lie algebra map. -/
def push (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) :
    PolyGroup F.realification →* PolyGroup G.realification :=
  mapOfSteps
    (hL := (F.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (hM := (G.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ)) (hφ.baseChange F G) wt)

theorem push_eq (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) (g : PolyGroup F.realification) :
    push F G φ hφ g = transport F G φ.toLinearMap hφ g := rfl

theorem push_coeff (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (α : Unit →₀ ℕ) :
    coefficients ((push F G φ hφ g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      realificationLieHom φ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) :=
  transport_coeff F G φ.toLinearMap hφ g α

theorem push_section (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered G F B) (hr : Function.RightInverse B φ)
    (g : PolyGroup G.realification) :
    push F G φ hφ (transport G F B hB g) = g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff, transport_coeff]
  exact linearMap_baseChange_rightInverse φ.toLinearMap B hr _

theorem push_eval (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (x : Unit → ℤ) :
    G.realification.polynomialOrbitEval wt x
      ((G.realification.polynomialOrbitCoordinates wt).symm (push F G φ hφ g)) =
    realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
      (F.realification.polynomialOrbitEval wt x
        ((F.realification.polynomialOrbitCoordinates wt).symm g)) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((φ.toLinearMap.baseChange ℝ).restrictScalars ℚ) (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

end Chowla.StepDrop
