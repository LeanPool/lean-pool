/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Padic

/-!
Fixed embedding at a finite place, abbreviating `PPlace.embedding`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace FinPlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

/-- The embedding for the change-of-base and affine solution constructions, given by
  `PPlace.embedding ⟨v, rfl⟩`. -/
def embedding : K →+* PadicAlgCl v.resPrime.val :=
  PPlace.embedding ⟨v, rfl⟩

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.abv x :=
  PPlace.norm_embedding (p := v.resPrime.val) ⟨v, rfl⟩ x

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
