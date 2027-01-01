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

/- EN.Certificate.ReplayCompact.Counts7Part010 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2355, in enumeration order. -/
def actions80 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK80 : compactStabilizer (2355 : ActiveMask 5) = actions80 := by
  decide +kernel

theorem maskCount80 : (compactKeysOfMask (2355 : ActiveMask 5)
    (compactStabilizer (2355 : ActiveMask 5))).length = 10 := by
  rw [actionsOK80, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount81 : (compactKeysOfMask (2358 : ActiveMask 5)
    (compactStabilizer (2358 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2359, in enumeration order. -/
def actions82 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK82 : compactStabilizer (2359 : ActiveMask 5) = actions82 := by
  decide +kernel

theorem maskCount82 : (compactKeysOfMask (2359 : ActiveMask 5)
    (compactStabilizer (2359 : ActiveMask 5))).length = 17 := by
  rw [actionsOK82, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2367, in enumeration order. -/
def actions83 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6,
    5]⟩, ⟨#[0, 2, 4, 1, 3, 5, 6], #[0, 3, 1, 4, 2, 5, 6]⟩, ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1,
    4, 2, 6, 5]⟩,
  ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩, ⟨#[0, 3, 1, 4, 2, 6, 5], #[0, 2, 4, 1, 3, 6,
    5]⟩, ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4,
    1, 2, 6, 5]⟩,
  ⟨#[0, 4, 2, 3, 1, 5, 6], #[0, 4, 2, 3, 1, 5, 6]⟩, ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6,
    5]⟩, ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3,
    2, 1, 6, 5]⟩
]

theorem actionsOK83 : compactStabilizer (2367 : ActiveMask 5) = actions83 := by
  decide +kernel

theorem maskCount83 : (compactKeysOfMask (2367 : ActiveMask 5)
    (compactStabilizer (2367 : ActiveMask 5))).length = 11 := by
  rw [actionsOK83, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount84 : (compactKeysOfMask (2380 : ActiveMask 5)
    (compactStabilizer (2380 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount85 : (compactKeysOfMask (2381 : ActiveMask 5)
    (compactStabilizer (2381 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount86 : (compactKeysOfMask (2383 : ActiveMask 5)
    (compactStabilizer (2383 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount87 : (compactKeysOfMask (2387 : ActiveMask 5)
    (compactStabilizer (2387 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 10 of the active mask enumeration, in canonical order. -/
def maskPart10 : List (ActiveMask 5) := [2355, 2358, 2359, 2367, 2380, 2381, 2383, 2387]
/-- Part 10 of the canonical pattern counts, in the corresponding mask order. -/
def countPart10 : List Nat := [10, 0, 17, 11, 0, 0, 0, 0]

theorem partCheck10 : maskPart10.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart10 := by
  simp only [maskPart10, countPart10, List.map_cons, List.map_nil, maskCount80, maskCount81,
    maskCount82, maskCount83, maskCount84, maskCount85, maskCount86, maskCount87]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part012 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2417, in enumeration order. -/
def actions96 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK96 : compactStabilizer (2417 : ActiveMask 5) = actions96 := by
  decide +kernel

theorem maskCount96 : (compactKeysOfMask (2417 : ActiveMask 5)
    (compactStabilizer (2417 : ActiveMask 5))).length = 16 := by
  rw [actionsOK96, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2419, in enumeration order. -/
def actions97 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK97 : compactStabilizer (2419 : ActiveMask 5) = actions97 := by
  decide +kernel

theorem maskCount97 : (compactKeysOfMask (2419 : ActiveMask 5)
    (compactStabilizer (2419 : ActiveMask 5))).length = 14 := by
  rw [actionsOK97, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2420, in enumeration order. -/
def actions98 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK98 : compactStabilizer (2420 : ActiveMask 5) = actions98 := by
  decide +kernel

theorem maskCount98 : (compactKeysOfMask (2420 : ActiveMask 5)
    (compactStabilizer (2420 : ActiveMask 5))).length = 16 := by
  rw [actionsOK98, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2421, in enumeration order. -/
def actions99 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK99 : compactStabilizer (2421 : ActiveMask 5) = actions99 := by
  decide +kernel

theorem maskCount99 : (compactKeysOfMask (2421 : ActiveMask 5)
    (compactStabilizer (2421 : ActiveMask 5))).length = 22 := by
  rw [actionsOK99, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2422, in enumeration order. -/
def actions100 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK100 : compactStabilizer (2422 : ActiveMask 5) = actions100 := by
  decide +kernel

theorem maskCount100 : (compactKeysOfMask (2422 : ActiveMask 5)
    (compactStabilizer (2422 : ActiveMask 5))).length = 22 := by
  rw [actionsOK100, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2423, in enumeration order. -/
def actions101 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK101 : compactStabilizer (2423 : ActiveMask 5) = actions101 := by
  decide +kernel

theorem maskCount101 : (compactKeysOfMask (2423 : ActiveMask 5)
    (compactStabilizer (2423 : ActiveMask 5))).length = 29 := by
  rw [actionsOK101, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2428, in enumeration order. -/
def actions102 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK102 : compactStabilizer (2428 : ActiveMask 5) = actions102 := by
  decide +kernel

theorem maskCount102 : (compactKeysOfMask (2428 : ActiveMask 5)
    (compactStabilizer (2428 : ActiveMask 5))).length = 14 := by
  rw [actionsOK102, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2429, in enumeration order. -/
def actions103 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK103 : compactStabilizer (2429 : ActiveMask 5) = actions103 := by
  decide +kernel

theorem maskCount103 : (compactKeysOfMask (2429 : ActiveMask 5)
    (compactStabilizer (2429 : ActiveMask 5))).length = 29 := by
  rw [actionsOK103, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 12 of the active mask enumeration, in canonical order. -/
def maskPart12 : List (ActiveMask 5) := [2417, 2419, 2420, 2421, 2422, 2423, 2428, 2429]
/-- Part 12 of the canonical pattern counts, in the corresponding mask order. -/
def countPart12 : List Nat := [16, 14, 16, 22, 22, 29, 14, 29]

theorem partCheck12 : maskPart12.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart12 := by
  simp only [maskPart12, countPart12, List.map_cons, List.map_nil, maskCount96, maskCount97,
    maskCount98, maskCount99, maskCount100, maskCount101, maskCount102, maskCount103]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part013 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2431, in enumeration order. -/
def actions104 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK104 : compactStabilizer (2431 : ActiveMask 5) = actions104 := by
  decide +kernel

theorem maskCount104 : (compactKeysOfMask (2431 : ActiveMask 5)
    (compactStabilizer (2431 : ActiveMask 5))).length = 22 := by
  rw [actionsOK104, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount105 : (compactKeysOfMask (2510 : ActiveMask 5)
    (compactStabilizer (2510 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount106 : (compactKeysOfMask (2511 : ActiveMask 5)
    (compactStabilizer (2511 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount107 : (compactKeysOfMask (2518 : ActiveMask 5)
    (compactStabilizer (2518 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount108 : (compactKeysOfMask (2519 : ActiveMask 5)
    (compactStabilizer (2519 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount109 : (compactKeysOfMask (2520 : ActiveMask 5)
    (compactStabilizer (2520 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount110 : (compactKeysOfMask (2521 : ActiveMask 5)
    (compactStabilizer (2521 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount111 : (compactKeysOfMask (2522 : ActiveMask 5)
    (compactStabilizer (2522 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 13 of the active mask enumeration, in canonical order. -/
def maskPart13 : List (ActiveMask 5) := [2431, 2510, 2511, 2518, 2519, 2520, 2521, 2522]
/-- Part 13 of the canonical pattern counts, in the corresponding mask order. -/
def countPart13 : List Nat := [22, 0, 0, 0, 0, 0, 0, 0]

theorem partCheck13 : maskPart13.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart13 := by
  simp only [maskPart13, countPart13, List.map_cons, List.map_nil, maskCount104, maskCount105,
    maskCount106, maskCount107, maskCount108, maskCount109, maskCount110, maskCount111]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part014 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount112 : (compactKeysOfMask (2523 : ActiveMask 5)
    (compactStabilizer (2523 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount113 : (compactKeysOfMask (2526 : ActiveMask 5)
    (compactStabilizer (2526 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount114 : (compactKeysOfMask (2527 : ActiveMask 5)
    (compactStabilizer (2527 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount115 : (compactKeysOfMask (2544 : ActiveMask 5)
    (compactStabilizer (2544 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2545, in enumeration order. -/
def actions116 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK116 : compactStabilizer (2545 : ActiveMask 5) = actions116 := by
  decide +kernel

theorem maskCount116 : (compactKeysOfMask (2545 : ActiveMask 5)
    (compactStabilizer (2545 : ActiveMask 5))).length = 17 := by
  rw [actionsOK116, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2546, in enumeration order. -/
def actions117 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK117 : compactStabilizer (2546 : ActiveMask 5) = actions117 := by
  decide +kernel

theorem maskCount117 : (compactKeysOfMask (2546 : ActiveMask 5)
    (compactStabilizer (2546 : ActiveMask 5))).length = 22 := by
  rw [actionsOK117, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2547, in enumeration order. -/
def actions118 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK118 : compactStabilizer (2547 : ActiveMask 5) = actions118 := by
  decide +kernel

theorem maskCount118 : (compactKeysOfMask (2547 : ActiveMask 5)
    (compactStabilizer (2547 : ActiveMask 5))).length = 29 := by
  rw [actionsOK118, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2550, in enumeration order. -/
def actions119 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK119 : compactStabilizer (2550 : ActiveMask 5) = actions119 := by
  decide +kernel

theorem maskCount119 : (compactKeysOfMask (2550 : ActiveMask 5)
    (compactStabilizer (2550 : ActiveMask 5))).length = 19 := by
  rw [actionsOK119, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 14 of the active mask enumeration, in canonical order. -/
def maskPart14 : List (ActiveMask 5) := [2523, 2526, 2527, 2544, 2545, 2546, 2547, 2550]
/-- Part 14 of the canonical pattern counts, in the corresponding mask order. -/
def countPart14 : List Nat := [0, 0, 0, 0, 17, 22, 29, 19]

theorem partCheck14 : maskPart14.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart14 := by
  simp only [maskPart14, countPart14, List.map_cons, List.map_nil, maskCount112, maskCount113,
    maskCount114, maskCount115, maskCount116, maskCount117, maskCount118, maskCount119]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part015 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2551, in enumeration order. -/
def actions120 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK120 : compactStabilizer (2551 : ActiveMask 5) = actions120 := by
  decide +kernel

theorem maskCount120 : (compactKeysOfMask (2551 : ActiveMask 5)
    (compactStabilizer (2551 : ActiveMask 5))).length = 25 := by
  rw [actionsOK120, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2552, in enumeration order. -/
def actions121 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK121 : compactStabilizer (2552 : ActiveMask 5) = actions121 := by
  decide +kernel

theorem maskCount121 : (compactKeysOfMask (2552 : ActiveMask 5)
    (compactStabilizer (2552 : ActiveMask 5))).length = 17 := by
  rw [actionsOK121, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2553, in enumeration order. -/
def actions122 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK122 : compactStabilizer (2553 : ActiveMask 5) = actions122 := by
  decide +kernel

theorem maskCount122 : (compactKeysOfMask (2553 : ActiveMask 5)
    (compactStabilizer (2553 : ActiveMask 5))).length = 23 := by
  rw [actionsOK122, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2554, in enumeration order. -/
def actions123 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK123 : compactStabilizer (2554 : ActiveMask 5) = actions123 := by
  decide +kernel

theorem maskCount123 : (compactKeysOfMask (2554 : ActiveMask 5)
    (compactStabilizer (2554 : ActiveMask 5))).length = 29 := by
  rw [actionsOK123, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2555, in enumeration order. -/
def actions124 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK124 : compactStabilizer (2555 : ActiveMask 5) = actions124 := by
  decide +kernel

theorem maskCount124 : (compactKeysOfMask (2555 : ActiveMask 5)
    (compactStabilizer (2555 : ActiveMask 5))).length = 37 := by
  rw [actionsOK124, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2558, in enumeration order. -/
def actions125 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK125 : compactStabilizer (2558 : ActiveMask 5) = actions125 := by
  decide +kernel

theorem maskCount125 : (compactKeysOfMask (2558 : ActiveMask 5)
    (compactStabilizer (2558 : ActiveMask 5))).length = 25 := by
  rw [actionsOK125, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2559, in enumeration order. -/
def actions126 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK126 : compactStabilizer (2559 : ActiveMask 5) = actions126 := by
  decide +kernel

theorem maskCount126 : (compactKeysOfMask (2559 : ActiveMask 5)
    (compactStabilizer (2559 : ActiveMask 5))).length = 32 := by
  rw [actionsOK126, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount127 : (compactKeysOfMask (2840 : ActiveMask 5)
    (compactStabilizer (2840 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 15 of the active mask enumeration, in canonical order. -/
def maskPart15 : List (ActiveMask 5) := [2551, 2552, 2553, 2554, 2555, 2558, 2559, 2840]
/-- Part 15 of the canonical pattern counts, in the corresponding mask order. -/
def countPart15 : List Nat := [25, 17, 23, 29, 37, 25, 32, 0]

theorem partCheck15 : maskPart15.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart15 := by
  simp only [maskPart15, countPart15, List.map_cons, List.map_nil, maskCount120, maskCount121,
    maskCount122, maskCount123, maskCount124, maskCount125, maskCount126, maskCount127]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part016 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount128 : (compactKeysOfMask (2841 : ActiveMask 5)
    (compactStabilizer (2841 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount129 : (compactKeysOfMask (2842 : ActiveMask 5)
    (compactStabilizer (2842 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount130 : (compactKeysOfMask (2843 : ActiveMask 5)
    (compactStabilizer (2843 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount131 : (compactKeysOfMask (2846 : ActiveMask 5)
    (compactStabilizer (2846 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount132 : (compactKeysOfMask (2847 : ActiveMask 5)
    (compactStabilizer (2847 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount133 : (compactKeysOfMask (2856 : ActiveMask 5)
    (compactStabilizer (2856 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount134 : (compactKeysOfMask (2857 : ActiveMask 5)
    (compactStabilizer (2857 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2858, in enumeration order. -/
def actions135 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK135 : compactStabilizer (2858 : ActiveMask 5) = actions135 := by
  decide +kernel

theorem maskCount135 : (compactKeysOfMask (2858 : ActiveMask 5)
    (compactStabilizer (2858 : ActiveMask 5))).length = 21 := by
  rw [actionsOK135, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 16 of the active mask enumeration, in canonical order. -/
def maskPart16 : List (ActiveMask 5) := [2841, 2842, 2843, 2846, 2847, 2856, 2857, 2858]
/-- Part 16 of the canonical pattern counts, in the corresponding mask order. -/
def countPart16 : List Nat := [0, 0, 0, 0, 0, 0, 0, 21]

theorem partCheck16 : maskPart16.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart16 := by
  simp only [maskPart16, countPart16, List.map_cons, List.map_nil, maskCount128, maskCount129,
    maskCount130, maskCount131, maskCount132, maskCount133, maskCount134, maskCount135]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part017 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2859, in enumeration order. -/
def actions136 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK136 : compactStabilizer (2859 : ActiveMask 5) = actions136 := by
  decide +kernel

theorem maskCount136 : (compactKeysOfMask (2859 : ActiveMask 5)
    (compactStabilizer (2859 : ActiveMask 5))).length = 28 := by
  rw [actionsOK136, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2862, in enumeration order. -/
def actions137 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK137 : compactStabilizer (2862 : ActiveMask 5) = actions137 := by
  decide +kernel

theorem maskCount137 : (compactKeysOfMask (2862 : ActiveMask 5)
    (compactStabilizer (2862 : ActiveMask 5))).length = 22 := by
  rw [actionsOK137, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2863, in enumeration order. -/
def actions138 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK138 : compactStabilizer (2863 : ActiveMask 5) = actions138 := by
  decide +kernel

theorem maskCount138 : (compactKeysOfMask (2863 : ActiveMask 5)
    (compactStabilizer (2863 : ActiveMask 5))).length = 29 := by
  rw [actionsOK138, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount139 : (compactKeysOfMask (2872 : ActiveMask 5)
    (compactStabilizer (2872 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount140 : (compactKeysOfMask (2873 : ActiveMask 5)
    (compactStabilizer (2873 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2874, in enumeration order. -/
def actions141 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK141 : compactStabilizer (2874 : ActiveMask 5) = actions141 := by
  decide +kernel

theorem maskCount141 : (compactKeysOfMask (2874 : ActiveMask 5)
    (compactStabilizer (2874 : ActiveMask 5))).length = 18 := by
  rw [actionsOK141, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2875, in enumeration order. -/
def actions142 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK142 : compactStabilizer (2875 : ActiveMask 5) = actions142 := by
  decide +kernel

theorem maskCount142 : (compactKeysOfMask (2875 : ActiveMask 5)
    (compactStabilizer (2875 : ActiveMask 5))).length = 24 := by
  rw [actionsOK142, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2878, in enumeration order. -/
def actions143 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK143 : compactStabilizer (2878 : ActiveMask 5) = actions143 := by
  decide +kernel

theorem maskCount143 : (compactKeysOfMask (2878 : ActiveMask 5)
    (compactStabilizer (2878 : ActiveMask 5))).length = 19 := by
  rw [actionsOK143, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 17 of the active mask enumeration, in canonical order. -/
def maskPart17 : List (ActiveMask 5) := [2859, 2862, 2863, 2872, 2873, 2874, 2875, 2878]
/-- Part 17 of the canonical pattern counts, in the corresponding mask order. -/
def countPart17 : List Nat := [28, 22, 29, 0, 0, 18, 24, 19]

theorem partCheck17 : maskPart17.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart17 := by
  simp only [maskPart17, countPart17, List.map_cons, List.map_nil, maskCount136, maskCount137,
    maskCount138, maskCount139, maskCount140, maskCount141, maskCount142, maskCount143]

end EN.Certificate.ReplayCompact.Counts7
end
