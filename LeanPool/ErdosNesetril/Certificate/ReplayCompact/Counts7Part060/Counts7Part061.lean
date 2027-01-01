/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060.Mask489Count

/-! Check the canonical pattern counts of part 61 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
/-- The automorphisms of the active graph with mask 41983, in enumeration order. -/
def actions488 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK488 : compactStabilizer (41983 : ActiveMask 5) = actions488 := by
  decide +kernel

theorem maskCount488 : (compactKeysOfMask (41983 : ActiveMask 5)
    (compactStabilizer (41983 : ActiveMask 5))).length = 24 := by
  rw [actionsOK488, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount490 : (compactKeysOfMask (42096 : ActiveMask 5)
    (compactStabilizer (42096 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount491 : (compactKeysOfMask (42097 : ActiveMask 5)
    (compactStabilizer (42097 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount492 : (compactKeysOfMask (42099 : ActiveMask 5)
    (compactStabilizer (42099 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 42100, in enumeration order. -/
def actions493 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
]

theorem actionsOK493 : compactStabilizer (42100 : ActiveMask 5) = actions493 := by
  decide +kernel

theorem maskCount493 : (compactKeysOfMask (42100 : ActiveMask 5)
    (compactStabilizer (42100 : ActiveMask 5))).length = 18 := by
  rw [actionsOK493, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42101, in enumeration order. -/
def actions494 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK494 : compactStabilizer (42101 : ActiveMask 5) = actions494 := by
  decide +kernel

theorem maskCount494 : (compactKeysOfMask (42101 : ActiveMask 5)
    (compactStabilizer (42101 : ActiveMask 5))).length = 36 := by
  rw [actionsOK494, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 42103, in enumeration order. -/
def actions495 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
]

theorem actionsOK495 : compactStabilizer (42103 : ActiveMask 5) = actions495 := by
  decide +kernel

theorem maskCount495 : (compactKeysOfMask (42103 : ActiveMask 5)
    (compactStabilizer (42103 : ActiveMask 5))).length = 27 := by
  rw [actionsOK495, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 61 of the active mask enumeration, in canonical order. -/
def maskPart61 : List (ActiveMask 5) := [41983, 42047, 42096, 42097, 42099, 42100, 42101, 42103]
/-- Part 61 of the canonical pattern counts, in the corresponding mask order. -/
def countPart61 : List Nat := [24, 7, 0, 0, 0, 18, 36, 27]

theorem partCheck61 : maskPart61.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart61 := by
  simp only [maskPart61, countPart61, List.map_cons, List.map_nil, maskCount488, maskCount489,
    maskCount490, maskCount491, maskCount492, maskCount493, maskCount494, maskCount495]

end EN.Certificate.ReplayCompact.Counts7
