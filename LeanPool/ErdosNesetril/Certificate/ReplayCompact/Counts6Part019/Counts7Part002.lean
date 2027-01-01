/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 2 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
theorem maskCount16 : (compactKeysOfMask (95 : ActiveMask 5)
    (compactStabilizer (95 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount17 : (compactKeysOfMask (124 : ActiveMask 5)
    (compactStabilizer (124 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 125, in enumeration order. -/
def actions18 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4,
    5]⟩, ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩, ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2,
    5, 3, 6, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3,
    5]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2,
    4, 6, 3, 5]⟩,
  ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3,
    4]⟩, ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩, ⟨#[0, 1, 2, 6, 4, 3, 5], #[0, 1, 2,
    5, 4, 6, 3]⟩,
  ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩, ⟨#[0, 1, 2, 6, 5, 3, 4], #[0, 1, 2, 5, 6, 4,
    3]⟩, ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩, ⟨#[0, 1, 2, 6, 3, 4, 5], #[0, 1, 2,
    4, 5, 6, 3]⟩
]

theorem actionsOK18 : compactStabilizer (125 : ActiveMask 5) = actions18 := by
  decide +kernel

theorem maskCount18 : (compactKeysOfMask (125 : ActiveMask 5)
    (compactStabilizer (125 : ActiveMask 5))).length = 7 := by
  rw [actionsOK18, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 127, in enumeration order. -/
def actions19 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩, ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4,
    5]⟩, ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩, ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2,
    5, 3, 6, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3,
    5]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2,
    4, 6, 3, 5]⟩,
  ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩, ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3,
    4]⟩, ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩, ⟨#[0, 1, 2, 6, 4, 3, 5], #[0, 1, 2,
    5, 4, 6, 3]⟩,
  ⟨#[0, 1, 2, 6, 5, 4, 3], #[0, 1, 2, 6, 5, 4, 3]⟩, ⟨#[0, 1, 2, 6, 5, 3, 4], #[0, 1, 2, 5, 6, 4,
    3]⟩, ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩, ⟨#[0, 1, 2, 6, 3, 4, 5], #[0, 1, 2,
    4, 5, 6, 3]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1,
    3, 6, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 6, 5, 4], #[0, 2, 1, 3, 6, 5, 4]⟩, ⟨#[0, 2, 1, 3, 6, 4, 5], #[0, 2, 1, 3, 5, 6,
    4]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4, 6]⟩, ⟨#[0, 2, 1, 4, 5, 6, 3], #[0, 2, 1, 6, 3, 4,
    5]⟩, ⟨#[0, 2, 1, 4, 6, 5, 3], #[0, 2, 1, 6, 3, 5, 4]⟩, ⟨#[0, 2, 1, 4, 6, 3, 5], #[0, 2, 1,
    5, 3, 6, 4]⟩,
  ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩, ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3,
    5]⟩, ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1, 4, 5, 3, 6]⟩, ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1,
    4, 6, 3, 5]⟩,
  ⟨#[0, 2, 1, 5, 6, 3, 4], #[0, 2, 1, 5, 6, 3, 4]⟩, ⟨#[0, 2, 1, 5, 6, 4, 3], #[0, 2, 1, 6, 5, 3,
    4]⟩, ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩, ⟨#[0, 2, 1, 6, 4, 3, 5], #[0, 2, 1,
    5, 4, 6, 3]⟩,
  ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩, ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4,
    3]⟩, ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩, ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1,
    4, 5, 6, 3]⟩
]

theorem actionsOK19 : compactStabilizer (127 : ActiveMask 5) = actions19 := by
  decide +kernel

theorem maskCount19 : (compactKeysOfMask (127 : ActiveMask 5)
    (compactStabilizer (127 : ActiveMask 5))).length = 8 := by
  rw [actionsOK19, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount20 : (compactKeysOfMask (198 : ActiveMask 5)
    (compactStabilizer (198 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount21 : (compactKeysOfMask (199 : ActiveMask 5)
    (compactStabilizer (199 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount22 : (compactKeysOfMask (202 : ActiveMask 5)
    (compactStabilizer (202 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount23 : (compactKeysOfMask (203 : ActiveMask 5)
    (compactStabilizer (203 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 2 of the active mask enumeration, in canonical order. -/
def maskPart2 : List (ActiveMask 5) := [95, 124, 125, 127, 198, 199, 202, 203]
/-- Part 2 of the canonical pattern counts, in the corresponding mask order. -/
def countPart2 : List Nat := [0, 0, 7, 8, 0, 0, 0, 0]

theorem partCheck2 : maskPart2.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart2 := by
  simp only [maskPart2, countPart2, List.map_cons, List.map_nil, maskCount16, maskCount17,
    maskCount18, maskCount19, maskCount20, maskCount21, maskCount22, maskCount23]

end EN.Certificate.ReplayCompact.Counts7
