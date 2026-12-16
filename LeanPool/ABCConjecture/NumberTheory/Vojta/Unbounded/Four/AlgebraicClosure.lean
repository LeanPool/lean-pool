/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Basic

/-!
# Algebraic closure for the four-term exceptional locus

The proof of `minimal_four_term_exception` uses curves over an algebraic
closure K of ℚ and number fields inside K. The algorithm represents
coefficients as algebraic complex numbers using `toQbar`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open OAI.NumberTheory.Transcendence

/-- The type of complex algebraic numbers. -/
abbrev AlgebraicNumbers : Type := qbar

/-- The fixed algebraic closure. -/
def K : Type := AlgebraicNumbers

-- Keep the field data hidden alongside K.
/-- The field structure on the fixed algebraic closure, inherited from the algebraic numbers. -/
@[implicit_reducible] def dataK : Field K := (inferInstance : Field qbar)
instance : Field K := dataK
instance : CharZero K := (inferInstance : CharZero qbar)
instance : IsAlgClosure ℚ K := (inferInstance : IsAlgClosure ℚ qbar)
instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ

/-- The identification of the fixed coefficient field with the algebraic numbers. -/
def toQbar : K ≃ₐ[ℚ] qbar := AlgEquiv.refl

end OAI.NumberTheory.Vojta.Unbounded.Four
