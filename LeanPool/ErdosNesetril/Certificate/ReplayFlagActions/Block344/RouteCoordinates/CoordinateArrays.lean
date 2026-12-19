/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.PackedCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.RouteNumerics

/-! Relate checked representative coordinates to array input. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block344

open EN.Certificate.ReplayGluingRows.Block344 VerifiedFlagAction

theorem coordinatesOfList (r : Array (Representative block root flagsPresent))
    (p : Array (ℕ × ℕ)) (h : p.toList = r.toList.map Representative.coordinates) :
    p = r.map Representative.coordinates := by
  exact Array.toList_inj.mp (by rw [Array.toList_map]; exact h)

end EN.Certificate.ReplayFlagActions.Block344

end
