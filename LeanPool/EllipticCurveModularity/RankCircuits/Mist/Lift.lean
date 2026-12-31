/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.Mist.Rule

/-! DiscreteLift comparisons to ℝ. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mist

/-- A strictly monotone map from a linear order into the real numbers. -/
structure DiscreteLift (α : Type) [LinearOrder α] where
  /-- The underlying map into the reals. -/
  f : α → ℝ
  mono : StrictMono f

/-- The strictly monotone cast of natural numbers into the reals. -/
def liftN : DiscreteLift ℕ := ⟨fun x => (x:ℝ), fun _ _ => Nat.cast_lt.mpr⟩
/-- The strictly monotone cast of integers into the reals. -/
def liftZ : DiscreteLift ℤ := ⟨fun x => (x:ℝ), fun _ _ => Int.cast_lt.mpr⟩

namespace DiscreteLift

variable {α : Type} [LinearOrder α] (l : DiscreteLift α) (x y : α)

lemma le : (x ≤ y) ↔ l.f x ≤ l.f y := l.mono.le_iff_le.symm
lemma lt : (x < y) ↔ l.f x < l.f y := l.mono.lt_iff_lt.symm
lemma eq : (x = y) ↔ l.f x = l.f y := l.mono.injective.eq_iff.symm

end DiscreteLift
end OAI.NumberTheory.RankCircuits.Mist
