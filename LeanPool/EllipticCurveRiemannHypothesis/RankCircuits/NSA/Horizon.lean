/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Sequences

/-! # The horizon and testable objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

/-- The horizon natural number: the maximum of the index and its horizon count. -/
def horizonN : ℕˢ := ★[i := idx](max i (horizonCount i))

/-- The proposition `b ≤ δ ^ n` on internal natural numbers. -/
@[internal] def underN (δ b : ℕˢ) (n : ℕ) : Prop := ★(b ≤ δ ^ n)

/-- An object is testable when it is finite and its cardinality is bounded by a standard power of
`horizonN`. -/
class Testable (A : Obj) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

/-- Plot indices: testable types in a common universe. -/
structure Probe where
  /-- The underlying object in universe three, which is testable. -/
  obj : Obj.{3}
  test : Testable obj

attribute [coe] Probe.obj
instance : Coe Probe Obj := ⟨Probe.obj⟩
instance : CoeSort Probe (Type 3) := ⟨fun I => I.obj.El⟩
attribute [instance] Probe.test

end OAI.NumberTheory.RankCircuits.NSA
