/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Adding two lexicographic optimizer comparisons after a splice (pl:4885–4894). -/

public section

namespace FPPCurvature

/-- Componentwise sums preserve two comparisons in the lexicographic order. -/
theorem splice_lex_add_le_add {a a' b b' s s' u u' : ℝ}
    (h₁ : toLex (a, s) ≤ toLex (a', s')) (h₂ : toLex (b, u) ≤ toLex (b', u')) :
    toLex (a + b, s + u) ≤ toLex (a' + b', s' + u') := by
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp h₁ with ha | ⟨ha, hs⟩ <;>
    rcases Prod.Lex.le_iff.mp h₂ with hb | ⟨hb, hu⟩
  · exact Or.inl (add_lt_add ha hb)
  · exact Or.inl (add_lt_add_of_lt_of_le ha hb.le)
  · exact Or.inl (add_lt_add_of_le_of_lt ha.le hb)
  · exact Or.inr ⟨congrArg₂ (· + ·) ha hb, add_le_add hs hu⟩

end FPPCurvature
