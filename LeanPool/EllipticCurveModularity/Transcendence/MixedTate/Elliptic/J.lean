/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

/-- The derivative of the modular `j` function with respect to `τ`. -/
def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
/-- The second derivative of the modular `j` function with respect to `τ`. -/
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in
/-- Basic uniformization properties. -/
class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
