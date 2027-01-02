/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tally.NSA
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.IPredTelescope

/-! # Past sets of a well-ordering -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth IPred

variable {I : Obj.{0}} {G : Scale}

/-- The set of `j` strictly before `i` in the chosen well-ordering relation. -/
@[internal] def past (i : I) : IPred I :=
  ★(fun j => WellOrderingRel j i)

@[simp] theorem not_past (i : I) : i ∉ past i := by
  standardize; exact irrefl _

theorem past_total {i j : I} (h : i ≠ j) : i ∈ past j ↔ j ∉ past i := by
  standardize with h
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  change i < j ↔ ¬ j < i
  rw [not_lt,lt_iff_le_and_ne]
  simp [h]

theorem telescope [G.Small I] (f : IPred I → G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i => f (plus i (past i)) - f (past i)) = f fullP - f emptyP := by
  refine sum_chain past not_past ?_ ?_ f
  · standardize
    exact fun _ _ _ => _root_.trans
  · intro i j h g; by_contra ne; exact h ((past_total ne).mpr g)
end OAI.NumberTheory.RankCircuits.MW
