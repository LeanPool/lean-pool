/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 62 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 42108, in enumeration order. -/
def actions496 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK496 : compactStabilizer (42108 : ActiveMask 5) = actions496 := by
  decide +kernel

theorem maskCount496 : (compactKeysOfMask (42108 : ActiveMask 5)
    (compactStabilizer (42108 : ActiveMask 5))).length = 19 := by
  rw [actionsOK496, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42109, in enumeration order. -/
def actions497 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK497 : compactStabilizer (42109 : ActiveMask 5) = actions497 := by
  decide +kernel

theorem maskCount497 : (compactKeysOfMask (42109 : ActiveMask 5)
    (compactStabilizer (42109 : ActiveMask 5))).length = 37 := by
  rw [actionsOK497, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42111, in enumeration order. -/
def actions498 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK498 : compactStabilizer (42111 : ActiveMask 5) = actions498 := by
  decide +kernel

theorem maskCount498 : (compactKeysOfMask (42111 : ActiveMask 5)
    (compactStabilizer (42111 : ActiveMask 5))).length = 28 := by
  rw [actionsOK498, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42218, in enumeration order. -/
def actions499 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK499 : compactStabilizer (42218 : ActiveMask 5) = actions499 := by
  decide +kernel

theorem maskCount499 : (compactKeysOfMask (42218 : ActiveMask 5)
    (compactStabilizer (42218 : ActiveMask 5))).length = 21 := by
  rw [actionsOK499, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42219, in enumeration order. -/
def actions500 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK500 : compactStabilizer (42219 : ActiveMask 5) = actions500 := by
  decide +kernel

theorem maskCount500 : (compactKeysOfMask (42219 : ActiveMask 5)
    (compactStabilizer (42219 : ActiveMask 5))).length = 27 := by
  rw [actionsOK500, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42220, in enumeration order. -/
def actions501 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK501 : compactStabilizer (42220 : ActiveMask 5) = actions501 := by
  decide +kernel

theorem maskCount501 : (compactKeysOfMask (42220 : ActiveMask 5)
    (compactStabilizer (42220 : ActiveMask 5))).length = 36 := by
  rw [actionsOK501, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42221, in enumeration order. -/
def actions502 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK502 : compactStabilizer (42221 : ActiveMask 5) = actions502 := by
  decide +kernel

theorem maskCount502 : (compactKeysOfMask (42221 : ActiveMask 5)
    (compactStabilizer (42221 : ActiveMask 5))).length = 45 := by
  rw [actionsOK502, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42222, in enumeration order. -/
def actions503 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK503 : compactStabilizer (42222 : ActiveMask 5) = actions503 := by
  decide +kernel

theorem maskCount503 : (compactKeysOfMask (42222 : ActiveMask 5)
    (compactStabilizer (42222 : ActiveMask 5))).length = 45 := by
  rw [actionsOK503, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 62 of the active mask enumeration, in canonical order. -/
def maskPart62 : List (ActiveMask 5) := [42108, 42109, 42111, 42218, 42219, 42220, 42221, 42222]
/-- Part 62 of the canonical pattern counts, in the corresponding mask order. -/
def countPart62 : List Nat := [19, 37, 28, 21, 27, 36, 45, 45]

theorem partCheck62 : maskPart62.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart62 := by
  simp only [maskPart62, countPart62, List.map_cons, List.map_nil, maskCount496, maskCount497,
    maskCount498, maskCount499, maskCount500, maskCount501, maskCount502, maskCount503]

end EN.Certificate.ReplayCompact.Counts7
