/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 5 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
theorem maskCount40 : (compactKeysOfMask (470 : ActiveMask 5)
    (compactStabilizer (470 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount41 : (compactKeysOfMask (471 : ActiveMask 5)
    (compactStabilizer (471 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount42 : (compactKeysOfMask (478 : ActiveMask 5)
    (compactStabilizer (478 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount43 : (compactKeysOfMask (479 : ActiveMask 5)
    (compactStabilizer (479 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 498, in enumeration order. -/
def actions44 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩, ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3,
    4]⟩, ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩, ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2,
    5, 6, 4, 3]⟩
]

theorem actionsOK44 : compactStabilizer (498 : ActiveMask 5) = actions44 := by
  decide +kernel

theorem maskCount44 : (compactKeysOfMask (498 : ActiveMask 5)
    (compactStabilizer (498 : ActiveMask 5))).length = 7 := by
  rw [actionsOK44, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 499, in enumeration order. -/
def actions45 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩, ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3,
    4]⟩, ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩, ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2,
    5, 6, 4, 3]⟩
]

theorem actionsOK45 : compactStabilizer (499 : ActiveMask 5) = actions45 := by
  decide +kernel

theorem maskCount45 : (compactKeysOfMask (499 : ActiveMask 5)
    (compactStabilizer (499 : ActiveMask 5))).length = 10 := by
  rw [actionsOK45, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 502, in enumeration order. -/
def actions46 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK46 : compactStabilizer (502 : ActiveMask 5) = actions46 := by
  decide +kernel

theorem maskCount46 : (compactKeysOfMask (502 : ActiveMask 5)
    (compactStabilizer (502 : ActiveMask 5))).length = 14 := by
  rw [actionsOK46, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 503, in enumeration order. -/
def actions47 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK47 : compactStabilizer (503 : ActiveMask 5) = actions47 := by
  decide +kernel

theorem maskCount47 : (compactKeysOfMask (503 : ActiveMask 5)
    (compactStabilizer (503 : ActiveMask 5))).length = 19 := by
  rw [actionsOK47, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 5 of the active mask enumeration, in canonical order. -/
def maskPart5 : List (ActiveMask 5) := [470, 471, 478, 479, 498, 499, 502, 503]
/-- Part 5 of the canonical pattern counts, in the corresponding mask order. -/
def countPart5 : List Nat := [0, 0, 0, 0, 7, 10, 14, 19]

theorem partCheck5 : maskPart5.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart5 := by
  simp only [maskPart5, countPart5, List.map_cons, List.map_nil, maskCount40, maskCount41,
    maskCount42, maskCount43, maskCount44, maskCount45, maskCount46, maskCount47]

end EN.Certificate.ReplayCompact.Counts7
