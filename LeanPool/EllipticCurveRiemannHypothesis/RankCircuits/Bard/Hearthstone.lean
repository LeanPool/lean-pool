/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Bard.Loft
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Kiln
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Clear harps form a kiln -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

namespace Archive

open MW Arena ScaleSeq
variable (z : Archive)

open scoped Square.CastFees
local notation "ρ" => topS.res

theorem kiln_clearHarp : Kiln z.ClearHarp := by
  rw [show z.ClearHarp = fun x => z.house x = 0 from
    funext fun _ => propext clearHarp_house]
  apply z.house.kiln
  · exact fun _ h t => ((clearHarp_house.mpr h).smul t).house
  intro x h
  rw [← Loss.envelope_zero]
  refine le_antisymm (le_by_small 1 (fun t p q => ?_)) (Loss.nonneg ..)
  obtain ⟨y,a,b⟩ := h t p
  cash only [p,q,a,b,x.d_nonneg y,z.house.envelope_le x y,x.d_comm y]

end Archive
end OAI.NumberTheory.RankCircuits
