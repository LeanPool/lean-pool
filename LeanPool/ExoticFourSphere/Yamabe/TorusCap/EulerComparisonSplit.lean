/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
A split short exact sequence of Banach spaces.
-/

namespace ExoticFourSphere

@[expose] public section

namespace Yamabe.TorusCap

variable {A B C : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- Exact sequence with complemented first term. -/
structure SplitQuot (i : A →L[ℝ] B) (p : B →L[ℝ] C) : Prop where
  left : ∃ r : B →L[ℝ] A, Function.LeftInverse r i
  exact (x : B) : p x = 0 ↔ ∃ a, i a = x
  surjective : Function.Surjective p

end Yamabe.TorusCap

end

end ExoticFourSphere
