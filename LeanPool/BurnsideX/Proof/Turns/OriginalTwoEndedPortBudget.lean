/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.TwoEndedObserver

/-! # The combined cost of changing both ends of an occurrence -/

@[expose] public section
namespace BurnsideX.Proof
open ART
private theorem port_excess_add_defect_lt {d e overlap : ℕ}
    (hLarge : 15 * d ≤ overlap) (hShort : e ≤ 15 * d) (hFine : overlap < d + e) :
    overlap - 15 * d + (15 * d - e) < d := by
  apply Nat.lt_of_add_lt_add_left (n := e)
  rw [← Nat.add_assoc, Nat.add_right_comm e (overlap - 15 * d) (15 * d - e),
    Nat.add_sub_of_le hShort, Nat.add_sub_of_le hLarge, Nat.add_comm e d]
  exact hFine

theorem bare_two_growth_port_budget {m : ℕ} (a : FreeGroup (Fin m))
    (hPrim : IsPrimitive a) (hCyclic : FreeGroup.IsCyclicallyReduced a.toWord)
    (body oL oR : List (Fin m × Bool)) (K : ℕ)
    (hFrac : body <+: (List.replicate K a.toWord).flatten)
    {d eL eR left right : ℕ} (hlen : a.toWord.length = d)
    (hObsL : oL <+: body) (hObsR : oR <:+ body)
    (hPeriodL : oL.HasPeriod eL) (hPeriodR : oR.HasPeriod eR)
    (hLongL : 15 * d < oL.length) (hLongR : 15 * d < oR.length)
    (hShortL : eL < 15 * d) (hShortR : eR < 15 * d)
    (hFineL : oL.length < d + eL) (hFineR : oR.length < d + eR)
    (hBudgetL : body.length < left + (15 * d + oL.length))
    (hBudgetR : body.length < right + (15 * d + oR.length)) :
    ∃ tL tR : ℕ, body.length < left + (30 * d + tL) ∧
      body.length < right + (30 * d + tR) ∧ tL + tR ≤ d + body.length % d := by
  let tL := oL.length - 15 * d
  let tR := oR.length - 15 * d
  let sL := 15 * d - eL
  let sR := 15 * d - eR
  have hsL : 0 < sL := Nat.sub_pos_of_lt hShortL
  have hsR : 0 < sR := Nat.sub_pos_of_lt hShortR
  have hLengthL : oL.length = 15 * d + tL := (Nat.add_sub_of_le hLongL.le).symm
  have hLengthR : oR.length = 15 * d + tR := (Nat.add_sub_of_le hLongR.le).symm
  have hGapL : eL + sL = 15 * d := Nat.add_sub_of_le hShortL.le
  have hGapR : eR + sR = 15 * d := Nat.add_sub_of_le hShortR.le
  have hSpanL : tL + sL < d := port_excess_add_defect_lt hLongL.le hShortL.le hFineL
  have hSpanR : tR + sR < d := port_excess_add_defect_lt hLongR.le hShortR.le hFineR
  have hJoint := observer_two_ended_period_excess_lt a hPrim hCyclic
    body oL oR K hFrac.isInfix hlen hObsL hObsR hPeriodL hPeriodR
    hLengthL hLengthR hGapL hGapR hsL hsR hSpanL hSpanR
  refine ⟨tL, tR, ?_, ?_, hJoint.le⟩
  · rw [hLengthL, ← Nat.add_assoc (15 * d) (15 * d) tL, ← Nat.add_mul] at hBudgetL
    exact hBudgetL
  · rw [hLengthR, ← Nat.add_assoc (15 * d) (15 * d) tR, ← Nat.add_mul] at hBudgetR
    exact hBudgetR

end BurnsideX.Proof
