/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Adelic.Defs

/-!
# A curve height

An elementary Weil function for a point divisor, by two rational functions (one local
parameter and one function with a single pole). Classical function-field language.
At exceptional evaluations (zero/pole), individual values may be junk; absolute heights
are determined up to bounded terms so changing finitely many values is harmless.
All global heights here are absolute logarithmic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

namespace CurveHeight

/-- A chosen uniformizing parameter of order one at the place. -/
def parameter (P : Place F) : F := Classical.epsilon fun x => P.ord x = 1

/-- A chosen function with a pole at the specified place and no pole elsewhere. -/
def singlePole (P : Place F) : F := Classical.epsilon fun x =>
  P.ord x < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord x

/-- The log absolute value of the residue of a function at the given place and embedding. -/
def ld (x : F) (P : Place F) (v : Emb K) : ℝ := Real.log (v.abv (P.res x))

/-- The nonnegative local weight measuring proximity using a uniformizer and a function with a
single pole. -/
def detector (P Q : Place F) (v : Emb K) : ℝ :=
  max 0 (min (-ld (parameter P) Q v) (ld (singlePole P) Q v))

/-- Extend the placewise local weights additively to divisors. -/
def loc (Q : Place F) : Divisor F →+ (Emb K → ℝ) :=
  Finsupp.liftAddHom fun P =>
    AddMonoidHom.mk' (fun n => n • detector P Q) (fun _ _ => add_smul ..)

end CurveHeight


/-- Additive height on divisors. -/
def divHt (Q : Place F) : Divisor F →+ ℝ :=
  (Emb.mean K).toAddMonoidHom.comp (CurveHeight.loc Q)

end OAI.NumberTheory.Vojta.Unbounded.Four
