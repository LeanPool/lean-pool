/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Cover in the Cyclic development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The shape alternatives for the cyclic number-field estimates: `square`, `hex`. -/
inductive Shape
  | square
  | hex
  deriving DecidableEq

namespace Shape

/-- The index of type `Shape → ℕ | .square => 2 | .hex => 3` used in the cyclic number-field
  estimates. -/
def n : Shape → ℕ
  | .square => 2
  | .hex => 3

/-- The parameter of type `Shape → ℕ | .square => 0 | .hex => 1` used in the cyclic
  number-field estimates. -/
def e : Shape → ℕ
  | .square => 0
  | .hex => 1

/-- The cyclotomic identity α² + e α + 1 = 0. -/
def Root (s : Shape) {K : Type*} [Field K] (w : K) : Prop :=
  w^2 + (s.e : K) * w + 1 = 0

/-- The row for the cyclic number-field estimates, given by `![1 - z, w - (-w - s.e)*z]`. -/
def row (s : Shape) {K : Type*} [Field K] (w z : K) : Fin 2 → K :=
  ![1 - z, w - (-w - s.e)*z]

/-- The delta for the cyclic number-field estimates, given by `Real.log (Real.sqrt (4 - (s.e :
  ℝ)^2))`. -/
def delta (s : Shape) : ℝ :=
  Real.log (Real.sqrt (4 - (s.e : ℝ)^2))

/-- Log norm of flag. Shorter if z^n=1, longer if z^n=-1. -/
def weightLog : Shape → (short : Bool) → ℝ
  | .square, true => 0
  | .square, false => Real.log 2 / 2
  | .hex, true => Real.log (4/3) / 4
  | .hex, false => Real.log 12 / 4

end Shape

end OAI.NumberTheory.Beal.Cyclic
