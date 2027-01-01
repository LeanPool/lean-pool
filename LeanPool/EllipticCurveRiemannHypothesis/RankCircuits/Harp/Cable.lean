/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.PatternSlice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Voucher

/-! # Cables of lines -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
variable {E : Env}

open Atlas

open scoped Classical in
/-- Two high factors at independent exponents in intervals. -/
@[internal] def cable (a b : Line E) (d e : ℕˢ) :=
  overlay (powers a d) (powers b e)

open scoped Classical in
theorem cable_apply (a b : Line E) (d e p) :
    cable a b d e p =
      a ^ hval (ifst p) * b ^ hval (isnd p) := by
  rw [cable,overlay_apply,powers_apply,powers_apply]

end OAI.NumberTheory.RankCircuits.Harp.Pattern
