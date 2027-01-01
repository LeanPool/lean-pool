/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteNumerics.CoordinateData
meta import LeanPool.ErdosNesetril.Replay.KernelRfl

/-! Check the numerical coordinate decoder on pages 1024 through 1039. -/

public section

namespace EN.Certificate.ReplayFlagActions.Block345

theorem coordinatePageRange1024 :
    (List.range' 1024 16).map coordinatePage = numericFrom32768.toList := by
  checked_rfl

end EN.Certificate.ReplayFlagActions.Block345
