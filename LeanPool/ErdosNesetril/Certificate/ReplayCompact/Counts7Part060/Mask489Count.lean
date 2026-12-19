/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060.Mask489Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Verify the number of canonical keys for the seven-vertex mask 42047. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount489 : (compactKeysOfMask (42047 : ActiveMask 5)
    (compactStabilizer (42047 : ActiveMask 5))).length = 7 := by
  rw [actionsOK489, compactKeysOfMask_seven_eq]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts7
