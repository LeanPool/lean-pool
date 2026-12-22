/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 19 on 6 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- The automorphisms of the active graph with mask 16383, in enumeration order. -/
def actions154 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩, ⟨#[0,
    2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩,
  ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩, ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩, ⟨#[0,
    3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1,
    0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩, ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩, ⟨#[1,
    2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩, ⟨#[1, 2, 3, 0, 5, 4], #[3, 0, 1, 2, 5, 4]⟩,
  ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩, ⟨#[1, 3, 2, 0, 5, 4], #[3, 0, 2, 1, 5, 4]⟩, ⟨#[1,
    3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩, ⟨#[1, 3, 0, 2, 5, 4], #[2, 0, 3, 1, 5, 4]⟩,
  ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩, ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩, ⟨#[2,
    1, 3, 0, 4, 5], #[3, 1, 0, 2, 4, 5]⟩, ⟨#[2, 1, 3, 0, 5, 4], #[3, 1, 0, 2, 5, 4]⟩,
  ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩, ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩, ⟨#[2,
    0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩, ⟨#[2, 0, 3, 1, 5, 4], #[1, 3, 0, 2, 5, 4]⟩,
  ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩, ⟨#[2,
    3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩, ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩,
  ⟨#[3, 1, 2, 0, 4, 5], #[3, 1, 2, 0, 4, 5]⟩, ⟨#[3, 1, 2, 0, 5, 4], #[3, 1, 2, 0, 5, 4]⟩, ⟨#[3,
    1, 0, 2, 4, 5], #[2, 1, 3, 0, 4, 5]⟩, ⟨#[3, 1, 0, 2, 5, 4], #[2, 1, 3, 0, 5, 4]⟩,
  ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩, ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩, ⟨#[3,
    2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩, ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩,
  ⟨#[3, 0, 2, 1, 4, 5], #[1, 3, 2, 0, 4, 5]⟩, ⟨#[3, 0, 2, 1, 5, 4], #[1, 3, 2, 0, 5, 4]⟩, ⟨#[3,
    0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩, ⟨#[3, 0, 1, 2, 5, 4], #[1, 2, 3, 0, 5, 4]⟩
]

theorem actionsOK154 : compactStabilizer (16383 : ActiveMask 4) = actions154 := by
  decide +kernel

theorem maskCount154 : (compactKeysOfMask (16383 : ActiveMask 4)
    (compactStabilizer (16383 : ActiveMask 4))).length = 42 := by
  rw [actionsOK154, compactKeysOfMask_grouped]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts6
