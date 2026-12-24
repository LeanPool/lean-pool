/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 66 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 42495, in enumeration order. -/
def actions528 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK528 : compactStabilizer (42495 : ActiveMask 5) = actions528 := by
  decide +kernel

theorem maskCount528 : (compactKeysOfMask (42495 : ActiveMask 5)
    (compactStabilizer (42495 : ActiveMask 5))).length = 58 := by
  rw [actionsOK528, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 43006, in enumeration order. -/
def actions529 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 5, 2, 4, 6], #[1, 0, 4,
    2, 5, 3, 6]⟩,
  ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3,
    6]⟩, ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK529 : compactStabilizer (43006 : ActiveMask 5) = actions529 := by
  decide +kernel

theorem maskCount529 : (compactKeysOfMask (43006 : ActiveMask 5)
    (compactStabilizer (43006 : ActiveMask 5))).length = 15 := by
  rw [actionsOK529, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 43007, in enumeration order. -/
def actions530 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 5, 2, 4, 6], #[1, 0, 4,
    2, 5, 3, 6]⟩,
  ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3,
    6]⟩, ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK530 : compactStabilizer (43007 : ActiveMask 5) = actions530 := by
  decide +kernel

theorem maskCount530 : (compactKeysOfMask (43007 : ActiveMask 5)
    (compactStabilizer (43007 : ActiveMask 5))).length = 19 := by
  rw [actionsOK530, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount531 : (compactKeysOfMask (43807 : ActiveMask 5)
    (compactStabilizer (43807 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 43814, in enumeration order. -/
def actions532 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK532 : compactStabilizer (43814 : ActiveMask 5) = actions532 := by
  decide +kernel

theorem maskCount532 : (compactKeysOfMask (43814 : ActiveMask 5)
    (compactStabilizer (43814 : ActiveMask 5))).length = 21 := by
  rw [actionsOK532, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 43815, in enumeration order. -/
def actions533 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK533 : compactStabilizer (43815 : ActiveMask 5) = actions533 := by
  decide +kernel

theorem maskCount533 : (compactKeysOfMask (43815 : ActiveMask 5)
    (compactStabilizer (43815 : ActiveMask 5))).length = 27 := by
  rw [actionsOK533, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 43821, in enumeration order. -/
def actions534 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 3, 5, 1, 4, 2, 6], #[0, 3, 5, 1, 4, 2, 6]⟩
]

theorem actionsOK534 : compactStabilizer (43821 : ActiveMask 5) = actions534 := by
  decide +kernel

theorem maskCount534 : (compactKeysOfMask (43821 : ActiveMask 5)
    (compactStabilizer (43821 : ActiveMask 5))).length = 27 := by
  rw [actionsOK534, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 43823, in enumeration order. -/
def actions535 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩
]

theorem actionsOK535 : compactStabilizer (43823 : ActiveMask 5) = actions535 := by
  decide +kernel

theorem maskCount535 : (compactKeysOfMask (43823 : ActiveMask 5)
    (compactStabilizer (43823 : ActiveMask 5))).length = 31 := by
  rw [actionsOK535, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 66 of the active mask enumeration, in canonical order. -/
def maskPart66 : List (ActiveMask 5) := [42495, 43006, 43007, 43807, 43814, 43815, 43821, 43823]
/-- Part 66 of the canonical pattern counts, in the corresponding mask order. -/
def countPart66 : List Nat := [58, 15, 19, 0, 21, 27, 27, 31]

theorem partCheck66 : maskPart66.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart66 := by
  simp only [maskPart66, countPart66, List.map_cons, List.map_nil, maskCount528, maskCount529,
    maskCount530, maskCount531, maskCount532, maskCount533, maskCount534, maskCount535]

end EN.Certificate.ReplayCompact.Counts7
