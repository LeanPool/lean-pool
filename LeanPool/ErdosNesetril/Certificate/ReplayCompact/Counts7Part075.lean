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

namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 44467, in enumeration order. -/
def actions600 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK600 : compactStabilizer (44467 : ActiveMask 5) = actions600 := by
  decide +kernel

theorem maskCount600 : (compactKeysOfMask (44467 : ActiveMask 5)
    (compactStabilizer (44467 : ActiveMask 5))).length = 31 := by
  rw [actionsOK600, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44470, in enumeration order. -/
def actions601 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK601 : compactStabilizer (44470 : ActiveMask 5) = actions601 := by
  decide +kernel

theorem maskCount601 : (compactKeysOfMask (44470 : ActiveMask 5)
    (compactStabilizer (44470 : ActiveMask 5))).length = 55 := by
  rw [actionsOK601, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44471, in enumeration order. -/
def actions602 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK602 : compactStabilizer (44471 : ActiveMask 5) = actions602 := by
  decide +kernel

theorem maskCount602 : (compactKeysOfMask (44471 : ActiveMask 5)
    (compactStabilizer (44471 : ActiveMask 5))).length = 66 := by
  rw [actionsOK602, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44472, in enumeration order. -/
def actions603 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK603 : compactStabilizer (44472 : ActiveMask 5) = actions603 := by
  decide +kernel

theorem maskCount603 : (compactKeysOfMask (44472 : ActiveMask 5)
    (compactStabilizer (44472 : ActiveMask 5))).length = 45 := by
  rw [actionsOK603, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44473, in enumeration order. -/
def actions604 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK604 : compactStabilizer (44473 : ActiveMask 5) = actions604 := by
  decide +kernel

theorem maskCount604 : (compactKeysOfMask (44473 : ActiveMask 5)
    (compactStabilizer (44473 : ActiveMask 5))).length = 55 := by
  rw [actionsOK604, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44474, in enumeration order. -/
def actions605 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK605 : compactStabilizer (44474 : ActiveMask 5) = actions605 := by
  decide +kernel

theorem maskCount605 : (compactKeysOfMask (44474 : ActiveMask 5)
    (compactStabilizer (44474 : ActiveMask 5))).length = 55 := by
  rw [actionsOK605, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44475, in enumeration order. -/
def actions606 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK606 : compactStabilizer (44475 : ActiveMask 5) = actions606 := by
  decide +kernel

theorem maskCount606 : (compactKeysOfMask (44475 : ActiveMask 5)
    (compactStabilizer (44475 : ActiveMask 5))).length = 66 := by
  rw [actionsOK606, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 44476, in enumeration order. -/
def actions607 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK607 : compactStabilizer (44476 : ActiveMask 5) = actions607 := by
  decide +kernel

theorem maskCount607 : (compactKeysOfMask (44476 : ActiveMask 5)
    (compactStabilizer (44476 : ActiveMask 5))).length = 55 := by
  rw [actionsOK607, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 75 of the active mask enumeration, in canonical order. -/
def maskPart75 : List (ActiveMask 5) := [44467, 44470, 44471, 44472, 44473, 44474, 44475, 44476]
/-- Part 75 of the canonical pattern counts, in the corresponding mask order. -/
def countPart75 : List Nat := [31, 55, 66, 45, 55, 55, 66, 55]

theorem partCheck75 : maskPart75.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart75 := by
  simp only [maskPart75, countPart75, List.map_cons, List.map_nil, maskCount600, maskCount601,
    maskCount602, maskCount603, maskCount604, maskCount605, maskCount606, maskCount607]

end EN.Certificate.ReplayCompact.Counts7
