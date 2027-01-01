/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 65 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 42431, in enumeration order. -/
def actions520 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK520 : compactStabilizer (42431 : ActiveMask 5) = actions520 := by
  decide +kernel

theorem maskCount520 : (compactKeysOfMask (42431 : ActiveMask 5)
    (compactStabilizer (42431 : ActiveMask 5))).length = 40 := by
  rw [actionsOK520, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42478, in enumeration order. -/
def actions521 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2,
    4, 3, 5, 6]⟩
]

theorem actionsOK521 : compactStabilizer (42478 : ActiveMask 5) = actions521 := by
  decide +kernel

theorem maskCount521 : (compactKeysOfMask (42478 : ActiveMask 5)
    (compactStabilizer (42478 : ActiveMask 5))).length = 23 := by
  rw [actionsOK521, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42479, in enumeration order. -/
def actions522 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2,
    4, 3, 5, 6]⟩
]

theorem actionsOK522 : compactStabilizer (42479 : ActiveMask 5) = actions522 := by
  decide +kernel

theorem maskCount522 : (compactKeysOfMask (42479 : ActiveMask 5)
    (compactStabilizer (42479 : ActiveMask 5))).length = 29 := by
  rw [actionsOK522, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42486, in enumeration order. -/
def actions523 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK523 : compactStabilizer (42486 : ActiveMask 5) = actions523 := by
  decide +kernel

theorem maskCount523 : (compactKeysOfMask (42486 : ActiveMask 5)
    (compactStabilizer (42486 : ActiveMask 5))).length = 30 := by
  rw [actionsOK523, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42487, in enumeration order. -/
def actions524 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK524 : compactStabilizer (42487 : ActiveMask 5) = actions524 := by
  decide +kernel

theorem maskCount524 : (compactKeysOfMask (42487 : ActiveMask 5)
    (compactStabilizer (42487 : ActiveMask 5))).length = 36 := by
  rw [actionsOK524, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42492, in enumeration order. -/
def actions525 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK525 : compactStabilizer (42492 : ActiveMask 5) = actions525 := by
  decide +kernel

theorem maskCount525 : (compactKeysOfMask (42492 : ActiveMask 5)
    (compactStabilizer (42492 : ActiveMask 5))).length = 23 := by
  rw [actionsOK525, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42493, in enumeration order. -/
def actions526 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK526 : compactStabilizer (42493 : ActiveMask 5) = actions526 := by
  decide +kernel

theorem maskCount526 : (compactKeysOfMask (42493 : ActiveMask 5)
    (compactStabilizer (42493 : ActiveMask 5))).length = 29 := by
  rw [actionsOK526, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42494, in enumeration order. -/
def actions527 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK527 : compactStabilizer (42494 : ActiveMask 5) = actions527 := by
  decide +kernel

theorem maskCount527 : (compactKeysOfMask (42494 : ActiveMask 5)
    (compactStabilizer (42494 : ActiveMask 5))).length = 48 := by
  rw [actionsOK527, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 65 of the active mask enumeration, in canonical order. -/
def maskPart65 : List (ActiveMask 5) := [42431, 42478, 42479, 42486, 42487, 42492, 42493, 42494]
/-- Part 65 of the canonical pattern counts, in the corresponding mask order. -/
def countPart65 : List Nat := [40, 23, 29, 30, 36, 23, 29, 48]

theorem partCheck65 : maskPart65.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart65 := by
  simp only [maskPart65, countPart65, List.map_cons, List.map_nil, maskCount520, maskCount521,
    maskCount522, maskCount523, maskCount524, maskCount525, maskCount526, maskCount527]

end EN.Certificate.ReplayCompact.Counts7
