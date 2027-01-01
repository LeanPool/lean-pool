/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.CoordinateData
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check the numerical coordinate decoder on pages 640 through 703. -/

public section

namespace EN.Certificate.ReplayFlagActions.Block345

theorem coordinatePageRange640 :
    (List.range' 640 64).map coordinatePage = numericFrom20480.toList := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345
