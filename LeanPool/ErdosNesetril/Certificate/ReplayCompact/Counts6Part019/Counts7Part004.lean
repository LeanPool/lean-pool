/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 4 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
theorem maskCount32 : (compactKeysOfMask (248 : ActiveMask 5)
    (compactStabilizer (248 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 249, in enumeration order. -/
def actions33 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK33 : compactStabilizer (249 : ActiveMask 5) = actions33 := by
  decide +kernel

theorem maskCount33 : (compactKeysOfMask (249 : ActiveMask 5)
    (compactStabilizer (249 : ActiveMask 5))).length = 8 := by
  rw [actionsOK33, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 250, in enumeration order. -/
def actions34 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK34 : compactStabilizer (250 : ActiveMask 5) = actions34 := by
  decide +kernel

theorem maskCount34 : (compactKeysOfMask (250 : ActiveMask 5)
    (compactStabilizer (250 : ActiveMask 5))).length = 11 := by
  rw [actionsOK34, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 251, in enumeration order. -/
def actions35 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK35 : compactStabilizer (251 : ActiveMask 5) = actions35 := by
  decide +kernel

theorem maskCount35 : (compactKeysOfMask (251 : ActiveMask 5)
    (compactStabilizer (251 : ActiveMask 5))).length = 16 := by
  rw [actionsOK35, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 254, in enumeration order. -/
def actions36 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK36 : compactStabilizer (254 : ActiveMask 5) = actions36 := by
  decide +kernel

theorem maskCount36 : (compactKeysOfMask (254 : ActiveMask 5)
    (compactStabilizer (254 : ActiveMask 5))).length = 10 := by
  rw [actionsOK36, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 255, in enumeration order. -/
def actions37 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK37 : compactStabilizer (255 : ActiveMask 5) = actions37 := by
  decide +kernel

theorem maskCount37 : (compactKeysOfMask (255 : ActiveMask 5)
    (compactStabilizer (255 : ActiveMask 5))).length = 14 := by
  rw [actionsOK37, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount38 : (compactKeysOfMask (462 : ActiveMask 5)
    (compactStabilizer (462 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount39 : (compactKeysOfMask (463 : ActiveMask 5)
    (compactStabilizer (463 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 4 of the active mask enumeration, in canonical order. -/
def maskPart4 : List (ActiveMask 5) := [248, 249, 250, 251, 254, 255, 462, 463]
/-- Part 4 of the canonical pattern counts, in the corresponding mask order. -/
def countPart4 : List Nat := [0, 8, 11, 16, 10, 14, 0, 0]

theorem partCheck4 : maskPart4.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart4 := by
  simp only [maskPart4, countPart4, List.map_cons, List.map_nil, maskCount32, maskCount33,
    maskCount34, maskCount35, maskCount36, maskCount37, maskCount38, maskCount39]

end EN.Certificate.ReplayCompact.Counts7
