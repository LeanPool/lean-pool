/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Rat

/-!
# Ambient field conventions

We use `ℂ` as a common ambient overfield. Automorphisms of this
ambient are abstract field automorphisms; continuous automorphisms
would not suffice!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- Intermediate fields of `ℂ` over `ℚ`. -/
abbrev Amb := IntermediateField ℚ ℂ
/-- The ring automorphisms of `ℂ`. -/
abbrev AutC := ℂ ≃+* ℂ

/-- The algebraic numbers in ℂ. -/
def alg : Amb := algebraicClosure ℚ ℂ

/-- The automorphism `g` fixes every element of the field `K`. -/
def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

end OAI.NumberTheory.ShaFiniteness
