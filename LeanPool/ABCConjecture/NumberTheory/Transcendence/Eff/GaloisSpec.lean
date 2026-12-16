/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Galois
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Tactic

/-!
# API for effective arithmetic and Galois action over qbar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- qbar is an effective field. -/
class EnumQbar : Prop where
  can : Can (enumField qbar)
attribute [effect] EnumQbar.can

/-- Tuple orbit algorithm (absolute Galois action). -/
class GQOrbit : Prop extends EnumQbar where
  orbit : Can (INPUT l : List qbar, FIND s : Finset (List qbar),
    ∀ t, t ∈ s ↔ ∃ σ : GQ, l.map σ = t)

end OAI.NumberTheory.Transcendence.Effective
