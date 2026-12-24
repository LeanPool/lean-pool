/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 6011, in enumeration order. -/
def actions136 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
]

theorem actionsOK136 : compactStabilizer (6011 : ActiveMask 4) = actions136 := by
  decide +kernel

theorem maskCount136 : (compactKeysOfMask (6011 : ActiveMask 4)
    (compactStabilizer (6011 : ActiveMask 4))).length = 203 := by
  rw [actionsOK136, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6014, in enumeration order. -/
def actions137 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK137 : compactStabilizer (6014 : ActiveMask 4) = actions137 := by
  decide +kernel

theorem maskCount137 : (compactKeysOfMask (6014 : ActiveMask 4)
    (compactStabilizer (6014 : ActiveMask 4))).length = 225 := by
  rw [actionsOK137, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6015, in enumeration order. -/
def actions138 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK138 : compactStabilizer (6015 : ActiveMask 4) = actions138 := by
  decide +kernel

theorem maskCount138 : (compactKeysOfMask (6015 : ActiveMask 4)
    (compactStabilizer (6015 : ActiveMask 4))).length = 276 := by
  rw [actionsOK138, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6142, in enumeration order. -/
def actions139 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩,
  ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩,
  ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩,
  ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
]

theorem actionsOK139 : compactStabilizer (6142 : ActiveMask 4) = actions139 := by
  decide +kernel

theorem maskCount139 : (compactKeysOfMask (6142 : ActiveMask 4)
    (compactStabilizer (6142 : ActiveMask 4))).length = 72 := by
  rw [actionsOK139, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6143, in enumeration order. -/
def actions140 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩,
  ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩,
  ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩,
  ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
]

theorem actionsOK140 : compactStabilizer (6143 : ActiveMask 4) = actions140 := by
  decide +kernel

theorem maskCount140 : (compactKeysOfMask (6143 : ActiveMask 4)
    (compactStabilizer (6143 : ActiveMask 4))).length = 92 := by
  rw [actionsOK140, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6654, in enumeration order. -/
def actions141 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩,
  ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩,
  ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩,
  ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩,
  ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩,
  ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩,
  ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
]

theorem actionsOK141 : compactStabilizer (6654 : ActiveMask 4) = actions141 := by
  decide +kernel

theorem maskCount141 : (compactKeysOfMask (6654 : ActiveMask 4)
    (compactStabilizer (6654 : ActiveMask 4))).length = 48 := by
  rw [actionsOK141, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6655, in enumeration order. -/
def actions142 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩,
  ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩,
  ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩,
  ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩,
  ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩,
  ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩,
  ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
]

theorem actionsOK142 : compactStabilizer (6655 : ActiveMask 4) = actions142 := by
  decide +kernel

theorem maskCount142 : (compactKeysOfMask (6655 : ActiveMask 4)
    (compactStabilizer (6655 : ActiveMask 4))).length = 61 := by
  rw [actionsOK142, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 7071, in enumeration order. -/
def actions143 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩,
  ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩,
  ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩,
  ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩,
  ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩,
  ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩, ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
]

theorem actionsOK143 : compactStabilizer (7071 : ActiveMask 4) = actions143 := by
  decide +kernel

theorem maskCount143 : (compactKeysOfMask (7071 : ActiveMask 4)
    (compactStabilizer (7071 : ActiveMask 4))).length = 49 := by
  rw [actionsOK143, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 17 of the active mask enumeration, in canonical order. -/
def maskPart17 : List (ActiveMask 4) := [6011, 6014, 6015, 6142, 6143, 6654, 6655, 7071]
/-- Part 17 of the canonical pattern counts, in the corresponding mask order. -/
def countPart17 : List Nat := [203, 225, 276, 72, 92, 48, 61, 49]

theorem partCheck17 : maskPart17.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart17 := by
  simp only [maskPart17, countPart17, List.map_cons, List.map_nil, maskCount136,
    maskCount137, maskCount138, maskCount139, maskCount140, maskCount141,
    maskCount142, maskCount143]


end EN.Certificate.ReplayCompact.Counts6
