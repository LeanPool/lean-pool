/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import Mathlib.NumberTheory.Height.NumberField

/-! # Algebraic tuples and the exponential graph -/

@[expose] public section

namespace ExponentialGraph

/-- The two blocks index the coordinates of `x` and of `exp ∘ x`, respectively. -/
abbrev Vars (n : ℕ) := Fin n ⊕ Fin n

/-- Algebraic tuples, taken in the given complex embedding. -/
abbrev AlgebraicTuple (n : ℕ) := Vars n → {z : ℂ // IsIntegral ℚ z}

/-- The joint degree of all the coordinates, not a product of individual degrees. -/
noncomputable def tupleDegree {n : ℕ} (γ : AlgebraicTuple n) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range fun j ↦ (γ j : ℂ)))

/-- The maximum of the absolute logarithmic heights (defined over each simple field). -/
noncomputable def maxHeight {n : ℕ} (γ : AlgebraicTuple n) : ℝ :=
  ⨆ j, NumberField.absLogHeight₁ (γ j : ℂ)

/-- The exponential graph with complex coordinates. -/
noncomputable def graph {n : ℕ} (x : Fin n → ℂ) : Vars n → ℂ :=
  Sum.elim x (fun j ↦ Complex.exp (x j))

/-- The error in the supremum norm on the two blocks of complex coordinates. -/
noncomputable def graphError {n : ℕ} (x : Fin n → ℂ) (γ : AlgebraicTuple n) : ℝ :=
  ‖graph x - fun j ↦ (γ j : ℂ)‖

end ExponentialGraph
