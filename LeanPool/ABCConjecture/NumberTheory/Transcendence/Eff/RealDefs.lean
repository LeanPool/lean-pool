/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.ExternalDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.AlgDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.MoreData

/-! # Exact and approximate real tasks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Give as a real algebraic number. -/
def exactR (x : ℝ) : ETask :=
  FIND z : AlgCode, (decodeAlg z : ℝ) = x

/-- Give as a complex algebraic number. -/
def exactC (x : ℂ) : ETask :=
  FIND z : ComplexCode, (decodeComplex z : ℂ) = x

/-- Approximate to arbitrary absolute precision. -/
def approxR (x : ℝ) : ETask :=
  INPUT n : ℕ, FIND q : ℚ, |x - (q : ℝ)| < (2 ^ n)⁻¹

/-- Obtain real approximations to both components of the complex number. -/
def approxC (x : ℂ) : ETask :=
  approxR x.re ∧ₑ approxR x.im

/-! Exact representation for subfields (transcendental elements, if any,
will have no names). In particular for qbar. -/

instance repRealAlg (K : IntermediateField ℚ ℝ) : ERep K := ⟨fun x => exactR x⟩

instance repComplexAlg (K : IntermediateField ℚ ℂ) : ERep K := ⟨fun x => exactC x⟩


end OAI.NumberTheory.Transcendence.Effective
