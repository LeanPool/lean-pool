/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayHeadExtension

/-! Check that the listed graph masks are minimal under vertex relabelling. -/

@[expose] public section

namespace EN.Certificate.ReplayMin.Minimum2

theorem minimum : ∀ m ∈ ([0, 1] : List (ActiveMask 0)), ∀ p, m ≤ permuteMask m p := by
  have h : ([0, 1] : List (ActiveMask 0)).all replayMinimumMask = true := by decide +kernel
  exact fun m hm => replayMinimumMask_sound m (List.all_eq_true.mp h m hm)

end EN.Certificate.ReplayMin.Minimum2
