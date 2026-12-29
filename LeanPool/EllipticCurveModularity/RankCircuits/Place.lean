/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Complex and p-adic embeddings of a field -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
/-- The completion `ℂ_[p]` of the algebraic closure of the `p`-adic numbers. -/
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

/-- The complex embeddings of `K`. -/
abbrev Arch := K →+* ℂ
/-- The embeddings of `K` into `ℂ_[p]`. -/
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
/-- A pair of a prime `p` and an embedding of `K` into `ℂ_[p]`. -/
abbrev FinPlace := Σ p, FinEmb K p

end OAI.NumberTheory.RankCircuits
