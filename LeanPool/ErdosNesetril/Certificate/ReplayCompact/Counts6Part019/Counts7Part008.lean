/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the canonical pattern counts of part 8 on 7 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7
theorem maskCount64 : (compactKeysOfMask (2265 : ActiveMask 5)
    (compactStabilizer (2265 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount65 : (compactKeysOfMask (2267 : ActiveMask 5)
    (compactStabilizer (2267 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount66 : (compactKeysOfMask (2271 : ActiveMask 5)
    (compactStabilizer (2271 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount67 : (compactKeysOfMask (2296 : ActiveMask 5)
    (compactStabilizer (2296 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2297, in enumeration order. -/
def actions68 : List CompactAction := [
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

theorem actionsOK68 : compactStabilizer (2297 : ActiveMask 5) = actions68 := by
  decide +kernel

theorem maskCount68 : (compactKeysOfMask (2297 : ActiveMask 5)
    (compactStabilizer (2297 : ActiveMask 5))).length = 12 := by
  rw [actionsOK68, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2299, in enumeration order. -/
def actions69 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1,
    3, 4, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4,
    5]⟩, ⟨#[0, 2, 1, 3, 6, 5, 4], #[0, 2, 1, 3, 6, 5, 4]⟩, ⟨#[0, 2, 1, 3, 6, 4, 5], #[0, 2, 1,
    3, 5, 6, 4]⟩
]

theorem actionsOK69 : compactStabilizer (2299 : ActiveMask 5) = actions69 := by
  decide +kernel

theorem maskCount69 : (compactKeysOfMask (2299 : ActiveMask 5)
    (compactStabilizer (2299 : ActiveMask 5))).length = 14 := by
  rw [actionsOK69, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2303, in enumeration order. -/
def actions70 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩, ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1,
    3, 6, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 6, 5, 4], #[0, 2, 1, 3, 6, 5, 4]⟩, ⟨#[0, 2, 1, 3, 6, 4, 5], #[0, 2, 1, 3, 5, 6,
    4]⟩, ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1,
    2, 4, 6, 5]⟩,
  ⟨#[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 5, 4, 6]⟩, ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4,
    5]⟩, ⟨#[0, 2, 3, 1, 6, 5, 4], #[0, 3, 1, 2, 6, 5, 4]⟩, ⟨#[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1,
    2, 5, 6, 4]⟩,
  ⟨#[0, 3, 2, 1, 4, 5, 6], #[0, 3, 2, 1, 4, 5, 6]⟩, ⟨#[0, 3, 2, 1, 4, 6, 5], #[0, 3, 2, 1, 4, 6,
    5]⟩, ⟨#[0, 3, 2, 1, 5, 4, 6], #[0, 3, 2, 1, 5, 4, 6]⟩, ⟨#[0, 3, 2, 1, 5, 6, 4], #[0, 3, 2,
    1, 6, 4, 5]⟩,
  ⟨#[0, 3, 2, 1, 6, 5, 4], #[0, 3, 2, 1, 6, 5, 4]⟩, ⟨#[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 5, 6,
    4]⟩, ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩, ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3,
    1, 4, 6, 5]⟩,
  ⟨#[0, 3, 1, 2, 5, 4, 6], #[0, 2, 3, 1, 5, 4, 6]⟩, ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4,
    5]⟩, ⟨#[0, 3, 1, 2, 6, 5, 4], #[0, 2, 3, 1, 6, 5, 4]⟩, ⟨#[0, 3, 1, 2, 6, 4, 5], #[0, 2, 3,
    1, 5, 6, 4]⟩
]

theorem actionsOK70 : compactStabilizer (2303 : ActiveMask 5) = actions70 := by
  decide +kernel

theorem maskCount70 : (compactKeysOfMask (2303 : ActiveMask 5)
    (compactStabilizer (2303 : ActiveMask 5))).length = 10 := by
  rw [actionsOK70, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount71 : (compactKeysOfMask (2319 : ActiveMask 5)
    (compactStabilizer (2319 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 8 of the active mask enumeration, in canonical order. -/
def maskPart8 : List (ActiveMask 5) := [2265, 2267, 2271, 2296, 2297, 2299, 2303, 2319]
/-- Part 8 of the canonical pattern counts, in the corresponding mask order. -/
def countPart8 : List Nat := [0, 0, 0, 0, 12, 14, 10, 0]

theorem partCheck8 : maskPart8.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart8 := by
  simp only [maskPart8, countPart8, List.map_cons, List.map_nil, maskCount64, maskCount65,
    maskCount66, maskCount67, maskCount68, maskCount69, maskCount70, maskCount71]

end EN.Certificate.ReplayCompact.Counts7
