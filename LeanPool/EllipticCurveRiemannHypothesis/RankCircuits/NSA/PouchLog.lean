/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Pouch

/-! # Logarithms of cardinalities -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

theorem hlog_card_mod (G : Scale) (I : NSA.Obj) [G.Small I] :
    G.Mod (hlog (hcard I)) := by
  have h : |hlog (hcard I)| ≤ (hcard I : ℝˢ) := by
    standardize
    generalize Nat.card I = n
    cases n with
    | zero => simp
    | succ n =>
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))]
      exact Real.log_le_self (by positivity)
  trop only [h,Scale.Small.mod (G:=G) (I:=I)]

end OAI.NumberTheory.RankCircuits.NSA
