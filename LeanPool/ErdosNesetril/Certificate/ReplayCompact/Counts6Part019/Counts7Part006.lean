/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 6 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 510, in enumeration order. -/
def actions48 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK48 : compactStabilizer (510 : ActiveMask 5) = actions48 := by
  decide +kernel

theorem maskCount48 : (compactKeysOfMask (510 : ActiveMask 5)
    (compactStabilizer (510 : ActiveMask 5))).length = 10 := by
  rw [actionsOK48, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 511, in enumeration order. -/
def actions49 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK49 : compactStabilizer (511 : ActiveMask 5) = actions49 := by
  decide +kernel

theorem maskCount49 : (compactKeysOfMask (511 : ActiveMask 5)
    (compactStabilizer (511 : ActiveMask 5))).length = 14 := by
  rw [actionsOK49, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount50 : (compactKeysOfMask (990 : ActiveMask 5)
    (compactStabilizer (990 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount51 : (compactKeysOfMask (991 : ActiveMask 5)
    (compactStabilizer (991 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 1006, in enumeration order. -/
def actions52 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6,
    5]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6, 5]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK52 : compactStabilizer (1006 : ActiveMask 5) = actions52 := by
  decide +kernel

theorem maskCount52 : (compactKeysOfMask (1006 : ActiveMask 5)
    (compactStabilizer (1006 : ActiveMask 5))).length = 8 := by
  rw [actionsOK52, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 1007, in enumeration order. -/
def actions53 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6,
    5]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6, 5]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK53 : compactStabilizer (1007 : ActiveMask 5) = actions53 := by
  decide +kernel

theorem maskCount53 : (compactKeysOfMask (1007 : ActiveMask 5)
    (compactStabilizer (1007 : ActiveMask 5))).length = 11 := by
  rw [actionsOK53, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 1022, in enumeration order. -/
def actions54 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩,
  ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4,
    6]⟩, ⟨#[0, 1, 3, 5, 4, 2, 6], #[0, 1, 5, 2, 4, 3, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4,
    6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3,
    5, 2, 4, 6]⟩,
  ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 3, 2, 4, 6], #[0, 1, 4,
    3, 5, 2, 6]⟩,
  ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩, ⟨#[0, 1, 5, 4, 2, 3, 6], #[0, 1, 4, 5, 3, 2,
    6]⟩, ⟨#[0, 1, 5, 2, 4, 3, 6], #[0, 1, 3, 5, 4, 2, 6]⟩, ⟨#[0, 1, 5, 2, 3, 4, 6], #[0, 1, 3,
    4, 5, 2, 6]⟩
]

theorem actionsOK54 : compactStabilizer (1022 : ActiveMask 5) = actions54 := by
  decide +kernel

theorem maskCount54 : (compactKeysOfMask (1022 : ActiveMask 5)
    (compactStabilizer (1022 : ActiveMask 5))).length = 9 := by
  rw [actionsOK54, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 1023, in enumeration order. -/
def actions55 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩,
  ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4,
    6]⟩, ⟨#[0, 1, 3, 5, 4, 2, 6], #[0, 1, 5, 2, 4, 3, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4,
    6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3,
    5, 2, 4, 6]⟩,
  ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩, ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 3, 2, 4, 6], #[0, 1, 4,
    3, 5, 2, 6]⟩,
  ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩, ⟨#[0, 1, 5, 4, 2, 3, 6], #[0, 1, 4, 5, 3, 2,
    6]⟩, ⟨#[0, 1, 5, 2, 4, 3, 6], #[0, 1, 3, 5, 4, 2, 6]⟩, ⟨#[0, 1, 5, 2, 3, 4, 6], #[0, 1, 3,
    4, 5, 2, 6]⟩
]

theorem actionsOK55 : compactStabilizer (1023 : ActiveMask 5) = actions55 := by
  decide +kernel

theorem maskCount55 : (compactKeysOfMask (1023 : ActiveMask 5)
    (compactStabilizer (1023 : ActiveMask 5))).length = 13 := by
  rw [actionsOK55, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 6 of the active mask enumeration, in canonical order. -/
def maskPart6 : List (ActiveMask 5) := [510, 511, 990, 991, 1006, 1007, 1022, 1023]
/-- Part 6 of the canonical pattern counts, in the corresponding mask order. -/
def countPart6 : List Nat := [10, 14, 0, 0, 8, 11, 9, 13]

theorem partCheck6 : maskPart6.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart6 := by
  simp only [maskPart6, countPart6, List.map_cons, List.map_nil, maskCount48, maskCount49,
    maskCount50, maskCount51, maskCount52, maskCount53, maskCount54, maskCount55]

end EN.Certificate.ReplayCompact.Counts7
