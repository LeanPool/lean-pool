/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Arch
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.CFT.Char

/-! # Odd characters and their admissibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local

namespace Arith.CFT.Char

variable {K : IntermediateField ℚ ℂ}

/-- Totally odd character of a totally real field. -/
def IsOdd [NumberField K] [IsTotallyReal K] (χ : GalChar K) : Prop :=
  ∀ g, χ (archConjK K g) = -1

/-- Nontrivial on the kernel of cyclotomy at p. -/
def Good (χ : GalChar K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ g : GK K, cycQ p g = 1 ∧ χ g ≠ 1

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
