/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 63 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 42223, in enumeration order. -/
def actions504 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK504 : compactStabilizer (42223 : ActiveMask 5) = actions504 := by
  decide +kernel

theorem maskCount504 : (compactKeysOfMask (42223 : ActiveMask 5)
    (compactStabilizer (42223 : ActiveMask 5))).length = 55 := by
  rw [actionsOK504, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42232, in enumeration order. -/
def actions505 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4,
    6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK505 : compactStabilizer (42232 : ActiveMask 5) = actions505 := by
  decide +kernel

theorem maskCount505 : (compactKeysOfMask (42232 : ActiveMask 5)
    (compactStabilizer (42232 : ActiveMask 5))).length = 13 := by
  rw [actionsOK505, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42233, in enumeration order. -/
def actions506 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4,
    6]⟩, ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩, ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK506 : compactStabilizer (42233 : ActiveMask 5) = actions506 := by
  decide +kernel

theorem maskCount506 : (compactKeysOfMask (42233 : ActiveMask 5)
    (compactStabilizer (42233 : ActiveMask 5))).length = 17 := by
  rw [actionsOK506, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42234, in enumeration order. -/
def actions507 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK507 : compactStabilizer (42234 : ActiveMask 5) = actions507 := by
  decide +kernel

theorem maskCount507 : (compactKeysOfMask (42234 : ActiveMask 5)
    (compactStabilizer (42234 : ActiveMask 5))).length = 45 := by
  rw [actionsOK507, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42235, in enumeration order. -/
def actions508 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK508 : compactStabilizer (42235 : ActiveMask 5) = actions508 := by
  decide +kernel

theorem maskCount508 : (compactKeysOfMask (42235 : ActiveMask 5)
    (compactStabilizer (42235 : ActiveMask 5))).length = 55 := by
  rw [actionsOK508, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42238, in enumeration order. -/
def actions509 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK509 : compactStabilizer (42238 : ActiveMask 5) = actions509 := by
  decide +kernel

theorem maskCount509 : (compactKeysOfMask (42238 : ActiveMask 5)
    (compactStabilizer (42238 : ActiveMask 5))).length = 31 := by
  rw [actionsOK509, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42239, in enumeration order. -/
def actions510 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩
]

theorem actionsOK510 : compactStabilizer (42239 : ActiveMask 5) = actions510 := by
  decide +kernel

theorem maskCount510 : (compactKeysOfMask (42239 : ActiveMask 5)
    (compactStabilizer (42239 : ActiveMask 5))).length = 38 := by
  rw [actionsOK510, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount511 : (compactKeysOfMask (42412 : ActiveMask 5)
    (compactStabilizer (42412 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 63 of the active mask enumeration, in canonical order. -/
def maskPart63 : List (ActiveMask 5) := [42223, 42232, 42233, 42234, 42235, 42238, 42239, 42412]
/-- Part 63 of the canonical pattern counts, in the corresponding mask order. -/
def countPart63 : List Nat := [55, 13, 17, 45, 55, 31, 38, 0]

theorem partCheck63 : maskPart63.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart63 := by
  simp only [maskPart63, countPart63, List.map_cons, List.map_nil, maskCount504, maskCount505,
    maskCount506, maskCount507, maskCount508, maskCount509, maskCount510, maskCount511]

end EN.Certificate.ReplayCompact.Counts7
