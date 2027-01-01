/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the stabilizer and compact canonical-key count for one graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 7103, in enumeration order. -/
def actions146 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK146 : compactStabilizer (7103 : ActiveMask 4) = actions146 := by
  decide +kernel

theorem maskCount146 : (compactKeysOfMask (7103 : ActiveMask 4)
    (compactStabilizer (7103 : ActiveMask 4))).length = 246 := by
  rw [actionsOK146, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 7166, in enumeration order. -/
def actions147 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK147 : compactStabilizer (7166 : ActiveMask 4) = actions147 := by
  decide +kernel

theorem maskCount147 : (compactKeysOfMask (7166 : ActiveMask 4)
    (compactStabilizer (7166 : ActiveMask 4))).length = 134 := by
  rw [actionsOK147, compactKeysOfMask_grouped]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts6
