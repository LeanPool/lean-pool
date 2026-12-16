/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Zeros
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Hurwitz

/-!
# Curve function field theory

Discharge the function-field inputs: places, degrees, weak
Riemann-Roch and a Hurwitz bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

public instance functionFieldTheory : FunctionFieldTheory :=
  FunctionField.finish

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

/-- On the normalization in F of the chart the local ring at
the induced point contains every function regular at the place. -/
public theorem Place.local_num (p : Place F) {A : Subalgebra K F} {t : F}
    (ht : t ∈ A) (hn : Nonconstant t) (hp : A ≤ p.O) {x : F} (hx : p.Reg x) :
    ∃ y : F, IsIntegral A y ∧ p.res y ≠ 0 ∧ IsIntegral A (x * y) :=
  FunctionField.local_num p ht hn hp hx

end OAI.NumberTheory.Vojta.Unbounded.Four
