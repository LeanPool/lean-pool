/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 64 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
theorem maskCount512 : (compactKeysOfMask (42413 : ActiveMask 5)
    (compactStabilizer (42413 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 42414, in enumeration order. -/
def actions513 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK513 : compactStabilizer (42414 : ActiveMask 5) = actions513 := by
  decide +kernel

theorem maskCount513 : (compactKeysOfMask (42414 : ActiveMask 5)
    (compactStabilizer (42414 : ActiveMask 5))).length = 31 := by
  rw [actionsOK513, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42415, in enumeration order. -/
def actions514 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK514 : compactStabilizer (42415 : ActiveMask 5) = actions514 := by
  decide +kernel

theorem maskCount514 : (compactKeysOfMask (42415 : ActiveMask 5)
    (compactStabilizer (42415 : ActiveMask 5))).length = 39 := by
  rw [actionsOK514, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42418, in enumeration order. -/
def actions515 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 5, 2, 4, 6], #[1, 0, 4, 2, 5, 3,
    6]⟩, ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4,
    5, 2, 3, 6]⟩
]

theorem actionsOK515 : compactStabilizer (42418 : ActiveMask 5) = actions515 := by
  decide +kernel

theorem maskCount515 : (compactKeysOfMask (42418 : ActiveMask 5)
    (compactStabilizer (42418 : ActiveMask 5))).length = 13 := by
  rw [actionsOK515, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42419, in enumeration order. -/
def actions516 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 5, 2, 4, 6], #[1, 0, 4, 2, 5, 3,
    6]⟩, ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4,
    5, 2, 3, 6]⟩
]

theorem actionsOK516 : compactStabilizer (42419 : ActiveMask 5) = actions516 := by
  decide +kernel

theorem maskCount516 : (compactKeysOfMask (42419 : ActiveMask 5)
    (compactStabilizer (42419 : ActiveMask 5))).length = 17 := by
  rw [actionsOK516, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42422, in enumeration order. -/
def actions517 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
]

theorem actionsOK517 : compactStabilizer (42422 : ActiveMask 5) = actions517 := by
  decide +kernel

theorem maskCount517 : (compactKeysOfMask (42422 : ActiveMask 5)
    (compactStabilizer (42422 : ActiveMask 5))).length = 37 := by
  rw [actionsOK517, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42423, in enumeration order. -/
def actions518 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
]

theorem actionsOK518 : compactStabilizer (42423 : ActiveMask 5) = actions518 := by
  decide +kernel

theorem maskCount518 : (compactKeysOfMask (42423 : ActiveMask 5)
    (compactStabilizer (42423 : ActiveMask 5))).length = 46 := by
  rw [actionsOK518, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42430, in enumeration order. -/
def actions519 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK519 : compactStabilizer (42430 : ActiveMask 5) = actions519 := by
  decide +kernel

theorem maskCount519 : (compactKeysOfMask (42430 : ActiveMask 5)
    (compactStabilizer (42430 : ActiveMask 5))).length = 32 := by
  rw [actionsOK519, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 64 of the active mask enumeration, in canonical order. -/
def maskPart64 : List (ActiveMask 5) := [42413, 42414, 42415, 42418, 42419, 42422, 42423, 42430]
/-- Part 64 of the canonical pattern counts, in the corresponding mask order. -/
def countPart64 : List Nat := [0, 31, 39, 13, 17, 37, 46, 32]

theorem partCheck64 : maskPart64.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart64 := by
  simp only [maskPart64, countPart64, List.map_cons, List.map_nil, maskCount512, maskCount513,
    maskCount514, maskCount515, maskCount516, maskCount517, maskCount518, maskCount519]

end EN.Certificate.ReplayCompact.Counts7
