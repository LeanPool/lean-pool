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

/- EN.Certificate.ReplayCompact.Counts2Part000 -/
section
namespace EN.Certificate.ReplayCompact.Counts2

theorem maskCount0 : (compactKeysOfMask (0 : ActiveMask 0)
    (compactStabilizer (0 : ActiveMask 0))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 1, in enumeration order. -/
def actions1 : List CompactAction := [
  ⟨#[0, 1], #[0, 1]⟩, ⟨#[1, 0], #[1, 0]⟩
]

theorem actionsOK1 : compactStabilizer (1 : ActiveMask 0) = actions1 := by
  decide +kernel

theorem maskCount1 : (compactKeysOfMask (1 : ActiveMask 0)
    (compactStabilizer (1 : ActiveMask 0))).length = 12 := by
  rw [actionsOK1, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 0 of the active mask enumeration, in canonical order. -/
def maskPart0 : List (ActiveMask 0) := [0, 1]
/-- Part 0 of the canonical pattern counts, in the corresponding mask order. -/
def countPart0 : List Nat := [0, 12]

theorem partCheck0 : maskPart0.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart0 := by
  simp only [maskPart0, countPart0, List.map_cons, List.map_nil, maskCount0, maskCount1]

end EN.Certificate.ReplayCompact.Counts2
end

/- EN.Certificate.ReplayCompact.Counts3Part000 -/
section
namespace EN.Certificate.ReplayCompact.Counts3

theorem maskCount0 : (compactKeysOfMask (0 : ActiveMask 1)
    (compactStabilizer (0 : ActiveMask 1))).length = 0 := by
  decide +kernel

theorem maskCount1 : (compactKeysOfMask (1 : ActiveMask 1)
    (compactStabilizer (1 : ActiveMask 1))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 3, in enumeration order. -/
def actions2 : List CompactAction := [
  ⟨#[0, 1, 2], #[0, 1, 2]⟩, ⟨#[0, 2, 1], #[0, 2, 1]⟩
]

theorem actionsOK2 : compactStabilizer (3 : ActiveMask 1) = actions2 := by
  decide +kernel

theorem maskCount2 : (compactKeysOfMask (3 : ActiveMask 1)
    (compactStabilizer (3 : ActiveMask 1))).length = 57 := by
  rw [actionsOK2, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 7, in enumeration order. -/
def actions3 : List CompactAction := [
  ⟨#[0, 1, 2], #[0, 1, 2]⟩, ⟨#[0, 2, 1], #[0, 2, 1]⟩, ⟨#[1, 0, 2], #[1, 0, 2]⟩, ⟨#[1, 2, 0], #[
    2, 0, 1]⟩,
  ⟨#[2, 1, 0], #[2, 1, 0]⟩, ⟨#[2, 0, 1], #[1, 2, 0]⟩
]

theorem actionsOK3 : compactStabilizer (7 : ActiveMask 1) = actions3 := by
  decide +kernel

theorem maskCount3 : (compactKeysOfMask (7 : ActiveMask 1)
    (compactStabilizer (7 : ActiveMask 1))).length = 44 := by
  rw [actionsOK3, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 0 of the active mask enumeration, in canonical order. -/
def maskPart0 : List (ActiveMask 1) := [0, 1, 3, 7]
/-- Part 0 of the canonical pattern counts, in the corresponding mask order. -/
def countPart0 : List Nat := [0, 0, 57, 44]

theorem partCheck0 : maskPart0.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart0 := by
  simp only [maskPart0, countPart0, List.map_cons, List.map_nil, maskCount0, maskCount1,
    maskCount2, maskCount3]

end EN.Certificate.ReplayCompact.Counts3
end

/- EN.Certificate.ReplayCompact.Counts4Part000 -/
section
/- EN.Certificate.ReplayCompact.Counts4Part000 -/
section
namespace EN.Certificate.ReplayCompact.Counts4

theorem maskCount0 : (compactKeysOfMask (0 : ActiveMask 2)
    (compactStabilizer (0 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem maskCount1 : (compactKeysOfMask (1 : ActiveMask 2)
    (compactStabilizer (1 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem maskCount2 : (compactKeysOfMask (3 : ActiveMask 2)
    (compactStabilizer (3 : ActiveMask 2))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 7, in enumeration order. -/
def actions3 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]
    ⟩, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩,
  ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
]

theorem actionsOK3 : compactStabilizer (7 : ActiveMask 2) = actions3 := by
  decide +kernel

theorem maskCount3 : (compactKeysOfMask (7 : ActiveMask 2)
    (compactStabilizer (7 : ActiveMask 2))).length = 48 := by
  rw [actionsOK3, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount4 : (compactKeysOfMask (11 : ActiveMask 2)
    (compactStabilizer (11 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem maskCount5 : (compactKeysOfMask (12 : ActiveMask 2)
    (compactStabilizer (12 : ActiveMask 2))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 13, in enumeration order. -/
def actions6 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
]

theorem actionsOK6 : compactStabilizer (13 : ActiveMask 2) = actions6 := by
  decide +kernel

theorem maskCount6 : (compactKeysOfMask (13 : ActiveMask 2)
    (compactStabilizer (13 : ActiveMask 2))).length = 108 := by
  rw [actionsOK6, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 15, in enumeration order. -/
def actions7 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
]

theorem actionsOK7 : compactStabilizer (15 : ActiveMask 2) = actions7 := by
  decide +kernel

theorem maskCount7 : (compactKeysOfMask (15 : ActiveMask 2)
    (compactStabilizer (15 : ActiveMask 2))).length = 201 := by
  rw [actionsOK7, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 0 of the active mask enumeration, in canonical order. -/
def maskPart0 : List (ActiveMask 2) := [0, 1, 3, 7, 11, 12, 13, 15]
/-- Part 0 of the canonical pattern counts, in the corresponding mask order. -/
def countPart0 : List Nat := [0, 0, 0, 48, 0, 0, 108, 201]

theorem partCheck0 : maskPart0.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart0 := by
  simp only [maskPart0, countPart0, List.map_cons, List.map_nil, maskCount0, maskCount1,
    maskCount2, maskCount3, maskCount4, maskCount5, maskCount6, maskCount7]

end EN.Certificate.ReplayCompact.Counts4
end

/- EN.Certificate.ReplayCompact.Counts4Part001 -/
section
namespace EN.Certificate.ReplayCompact.Counts4

/-- The automorphisms of the active graph with mask 30, in enumeration order. -/
def actions8 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]
    ⟩, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩,
  ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩, ⟨#[2, 3, 1, 0], #[3, 2, 0, 1]⟩, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]
    ⟩, ⟨#[3, 2, 0, 1], #[2, 3, 1, 0]⟩
]

theorem actionsOK8 : compactStabilizer (30 : ActiveMask 2) = actions8 := by
  decide +kernel

theorem maskCount8 : (compactKeysOfMask (30 : ActiveMask 2)
    (compactStabilizer (30 : ActiveMask 2))).length = 54 := by
  rw [actionsOK8, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 31, in enumeration order. -/
def actions9 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]
    ⟩, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
]

theorem actionsOK9 : compactStabilizer (31 : ActiveMask 2) = actions9 := by
  decide +kernel

theorem maskCount9 : (compactKeysOfMask (31 : ActiveMask 2)
    (compactStabilizer (31 : ActiveMask 2))).length = 153 := by
  rw [actionsOK9, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 29, in enumeration order. -/
def actions10 : List CompactAction := [
  ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]
    ⟩, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩,
  ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]
    ⟩, ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩,
  ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩, ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]
    ⟩, ⟨#[1, 3, 0, 2], #[2, 0, 3, 1]⟩,
  ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩, ⟨#[2, 1, 3, 0], #[3, 1, 0, 2]⟩, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]
    ⟩, ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩,
  ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩, ⟨#[2, 3, 1, 0], #[3, 2, 0, 1]⟩, ⟨#[3, 1, 2, 0], #[3, 1, 2, 0]
    ⟩, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩,
  ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩, ⟨#[3, 2, 0, 1], #[2, 3, 1, 0]⟩, ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]
    ⟩, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩
]

theorem actionsOK10 : compactStabilizer (63 : ActiveMask 2) = actions10 := by
  decide +kernel

theorem maskCount10 : (compactKeysOfMask (63 : ActiveMask 2)
    (compactStabilizer (63 : ActiveMask 2))).length = 49 := by
  rw [actionsOK10, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 1 of the active mask enumeration, in canonical order. -/
def maskPart1 : List (ActiveMask 2) := [30, 31, 63]
/-- Part 1 of the canonical pattern counts, in the corresponding mask order. -/
def countPart1 : List Nat := [54, 153, 49]

theorem partCheck1 : maskPart1.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart1 := by
  simp only [maskPart1, countPart1, List.map_cons, List.map_nil, maskCount8, maskCount9,
    maskCount10]

end EN.Certificate.ReplayCompact.Counts4
end
end

/- EN.Certificate.ReplayCompact.Counts5Part000 -/
section
/- EN.Certificate.ReplayCompact.Counts5Part000 -/
section
namespace EN.Certificate.ReplayCompact.Counts5

theorem maskCount0 : (compactKeysOfMask (0 : ActiveMask 3)
    (compactStabilizer (0 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount1 : (compactKeysOfMask (1 : ActiveMask 3)
    (compactStabilizer (1 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount2 : (compactKeysOfMask (3 : ActiveMask 3)
    (compactStabilizer (3 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount3 : (compactKeysOfMask (7 : ActiveMask 3)
    (compactStabilizer (7 : ActiveMask 3))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 15, in enumeration order. -/
def actions4 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 1, 3, 2, 4],
    #[0, 1, 3, 2, 4]⟩, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩,
  ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩,
  ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩, ⟨#[0, 2, 4, 3, 1],
    #[0, 4, 1, 3, 2]⟩, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩,
  ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩, ⟨#[0, 3, 1, 2, 4],
    #[0, 2, 3, 1, 4]⟩, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩,
  ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩, ⟨#[0, 4, 2, 3, 1],
    #[0, 4, 2, 3, 1]⟩, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩,
  ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩, ⟨#[0, 4, 1, 3, 2],
    #[0, 2, 4, 3, 1]⟩, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
]

theorem actionsOK4 : compactStabilizer (15 : ActiveMask 3) = actions4 := by
  decide +kernel

theorem maskCount4 : (compactKeysOfMask (15 : ActiveMask 3)
    (compactStabilizer (15 : ActiveMask 3))).length = 23 := by
  rw [actionsOK4, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount5 : (compactKeysOfMask (19 : ActiveMask 3)
    (compactStabilizer (19 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount6 : (compactKeysOfMask (20 : ActiveMask 3)
    (compactStabilizer (20 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount7 : (compactKeysOfMask (21 : ActiveMask 3)
    (compactStabilizer (21 : ActiveMask 3))).length = 0 := by
  decide +kernel

/-- Part 0 of the active mask enumeration, in canonical order. -/
def maskPart0 : List (ActiveMask 3) := [0, 1, 3, 7, 15, 19, 20, 21]
/-- Part 0 of the canonical pattern counts, in the corresponding mask order. -/
def countPart0 : List Nat := [0, 0, 0, 0, 23, 0, 0, 0]

theorem partCheck0 : maskPart0.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart0 := by
  simp only [maskPart0, countPart0, List.map_cons, List.map_nil, maskCount0, maskCount1,
    maskCount2, maskCount3, maskCount4, maskCount5, maskCount6, maskCount7]

end EN.Certificate.ReplayCompact.Counts5
end

/- EN.Certificate.ReplayCompact.Counts5Part001 -/
section
namespace EN.Certificate.ReplayCompact.Counts5

theorem maskCount8 : (compactKeysOfMask (23 : ActiveMask 3)
    (compactStabilizer (23 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount9 : (compactKeysOfMask (28 : ActiveMask 3)
    (compactStabilizer (28 : ActiveMask 3))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 29, in enumeration order. -/
def actions10 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
]

theorem actionsOK10 : compactStabilizer (29 : ActiveMask 3) = actions10 := by
  decide +kernel

theorem maskCount10 : (compactKeysOfMask (29 : ActiveMask 3)
    (compactStabilizer (29 : ActiveMask 3))).length = 127 := by
  rw [actionsOK10, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 31, in enumeration order. -/
def actions11 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
]

theorem actionsOK11 : compactStabilizer (31 : ActiveMask 3) = actions11 := by
  decide +kernel

theorem maskCount11 : (compactKeysOfMask (31 : ActiveMask 3)
    (compactStabilizer (31 : ActiveMask 3))).length = 121 := by
  rw [actionsOK11, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount12 : (compactKeysOfMask (54 : ActiveMask 3)
    (compactStabilizer (54 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount13 : (compactKeysOfMask (55 : ActiveMask 3)
    (compactStabilizer (55 : ActiveMask 3))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 61, in enumeration order. -/
def actions14 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
]

theorem actionsOK14 : compactStabilizer (58 : ActiveMask 3) = actions14 := by
  decide +kernel

theorem maskCount14 : (compactKeysOfMask (58 : ActiveMask 3)
    (compactStabilizer (58 : ActiveMask 3))).length = 110 := by
  rw [actionsOK14, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 63, in enumeration order. -/
def actions15 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
]

theorem actionsOK15 : compactStabilizer (59 : ActiveMask 3) = actions15 := by
  decide +kernel

theorem maskCount15 : (compactKeysOfMask (59 : ActiveMask 3)
    (compactStabilizer (59 : ActiveMask 3))).length = 165 := by
  rw [actionsOK15, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 1 of the active mask enumeration, in canonical order. -/
def maskPart1 : List (ActiveMask 3) := [23, 28, 29, 31, 54, 55, 58, 59]
/-- Part 1 of the canonical pattern counts, in the corresponding mask order. -/
def countPart1 : List Nat := [0, 0, 127, 121, 0, 0, 110, 165]

theorem partCheck1 : maskPart1.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart1 := by
  simp only [maskPart1, countPart1, List.map_cons, List.map_nil, maskCount8, maskCount9,
    maskCount10, maskCount11, maskCount12, maskCount13, maskCount14, maskCount15]

end EN.Certificate.ReplayCompact.Counts5
end

/- EN.Certificate.ReplayCompact.Counts5Part002 -/
section
namespace EN.Certificate.ReplayCompact.Counts5

/-- The automorphisms of the active graph with mask 62, in enumeration order. -/
def actions16 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
]

theorem actionsOK16 : compactStabilizer (62 : ActiveMask 3) = actions16 := by
  decide +kernel

theorem maskCount16 : (compactKeysOfMask (62 : ActiveMask 3)
    (compactStabilizer (62 : ActiveMask 3))).length = 174 := by
  rw [actionsOK16, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 63, in enumeration order. -/
def actions17 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
]

theorem actionsOK17 : compactStabilizer (63 : ActiveMask 3) = actions17 := by
  decide +kernel

theorem maskCount17 : (compactKeysOfMask (63 : ActiveMask 3)
    (compactStabilizer (63 : ActiveMask 3))).length = 248 := by
  rw [actionsOK17, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 126, in enumeration order. -/
def actions18 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 1, 3, 2, 4],
    #[0, 1, 3, 2, 4]⟩, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩,
  ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩, ⟨#[1, 0, 2, 3, 4],
    #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩,
  ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩, ⟨#[1, 0, 4, 3, 2],
    #[1, 0, 4, 3, 2]⟩, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
]

theorem actionsOK18 : compactStabilizer (126 : ActiveMask 3) = actions18 := by
  decide +kernel

theorem maskCount18 : (compactKeysOfMask (126 : ActiveMask 3)
    (compactStabilizer (126 : ActiveMask 3))).length = 57 := by
  rw [actionsOK18, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 127, in enumeration order. -/
def actions19 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 1, 3, 2, 4],
    #[0, 1, 3, 2, 4]⟩, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩,
  ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩, ⟨#[1, 0, 2, 3, 4],
    #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩,
  ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩, ⟨#[1, 0, 4, 3, 2],
    #[1, 0, 4, 3, 2]⟩, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
]

theorem actionsOK19 : compactStabilizer (127 : ActiveMask 3) = actions19 := by
  decide +kernel

theorem maskCount19 : (compactKeysOfMask (127 : ActiveMask 3)
    (compactStabilizer (127 : ActiveMask 3))).length = 81 := by
  rw [actionsOK19, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount20 : (compactKeysOfMask (183 : ActiveMask 3)
    (compactStabilizer (183 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem maskCount21 : (compactKeysOfMask (184 : ActiveMask 3)
    (compactStabilizer (184 : ActiveMask 3))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 185, in enumeration order. -/
def actions22 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
]

theorem actionsOK22 : compactStabilizer (185 : ActiveMask 3) = actions22 := by
  decide +kernel

theorem maskCount22 : (compactKeysOfMask (185 : ActiveMask 3)
    (compactStabilizer (185 : ActiveMask 3))).length = 196 := by
  rw [actionsOK22, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 121, in enumeration order. -/
def actions23 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
]

theorem actionsOK23 : compactStabilizer (187 : ActiveMask 3) = actions23 := by
  decide +kernel

theorem maskCount23 : (compactKeysOfMask (187 : ActiveMask 3)
    (compactStabilizer (187 : ActiveMask 3))).length = 248 := by
  rw [actionsOK23, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 2 of the active mask enumeration, in canonical order. -/
def maskPart2 : List (ActiveMask 3) := [62, 63, 126, 127, 183, 184, 185, 187]
/-- Part 2 of the canonical pattern counts, in the corresponding mask order. -/
def countPart2 : List Nat := [174, 248, 57, 81, 0, 0, 196, 248]

theorem partCheck2 : maskPart2.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart2 := by
  simp only [maskPart2, countPart2, List.map_cons, List.map_nil, maskCount16, maskCount17,
    maskCount18, maskCount19, maskCount20, maskCount21, maskCount22, maskCount23]

end EN.Certificate.ReplayCompact.Counts5
end

/- EN.Certificate.ReplayCompact.Counts5Part003 -/
section
namespace EN.Certificate.ReplayCompact.Counts5

/-- The automorphisms of the active graph with mask 122, in enumeration order. -/
def actions24 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩,
  ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
]

theorem actionsOK24 : compactStabilizer (191 : ActiveMask 3) = actions24 := by
  decide +kernel

theorem maskCount24 : (compactKeysOfMask (191 : ActiveMask 3)
    (compactStabilizer (191 : ActiveMask 3))).length = 144 := by
  rw [actionsOK24, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 123, in enumeration order. -/
def actions25 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩, ⟨#[0, 2, 1, 4, 3],
    #[0, 2, 1, 4, 3]⟩, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩,
  ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩, ⟨#[0, 4, 2, 3, 1],
    #[0, 4, 2, 3, 1]⟩, ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
]

theorem actionsOK25 : compactStabilizer (207 : ActiveMask 3) = actions25 := by
  decide +kernel

theorem maskCount25 : (compactKeysOfMask (207 : ActiveMask 3)
    (compactStabilizer (207 : ActiveMask 3))).length = 93 := by
  rw [actionsOK25, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 126, in enumeration order. -/
def actions26 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩, ⟨#[1, 0, 3, 2, 4],
    #[1, 0, 3, 2, 4]⟩, ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩,
  ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩, ⟨#[2, 4, 0, 3, 1], #[2, 4, 0, 3, 1]⟩, ⟨#[3, 1, 4, 0, 2],
    #[3, 1, 4, 0, 2]⟩, ⟨#[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1]⟩,
  ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩, ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
]

theorem actionsOK26 : compactStabilizer (220 : ActiveMask 3) = actions26 := by
  decide +kernel

theorem maskCount26 : (compactKeysOfMask (220 : ActiveMask 3)
    (compactStabilizer (220 : ActiveMask 3))).length = 39 := by
  rw [actionsOK26, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 127, in enumeration order. -/
def actions27 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
]

theorem actionsOK27 : compactStabilizer (221 : ActiveMask 3) = actions27 := by
  decide +kernel

theorem maskCount27 : (compactKeysOfMask (221 : ActiveMask 3)
    (compactStabilizer (221 : ActiveMask 3))).length = 233 := by
  rw [actionsOK27, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 223, in enumeration order. -/
def actions28 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
]

theorem actionsOK28 : compactStabilizer (223 : ActiveMask 3) = actions28 := by
  decide +kernel

theorem maskCount28 : (compactKeysOfMask (223 : ActiveMask 3)
    (compactStabilizer (223 : ActiveMask 3))).length = 304 := by
  rw [actionsOK28, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 254, in enumeration order. -/
def actions29 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩, ⟨#[1, 0, 2, 3, 4],
    #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
]

theorem actionsOK29 : compactStabilizer (254 : ActiveMask 3) = actions29 := by
  decide +kernel

theorem maskCount29 : (compactKeysOfMask (254 : ActiveMask 3)
    (compactStabilizer (254 : ActiveMask 3))).length = 185 := by
  rw [actionsOK29, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 246, in enumeration order. -/
def actions30 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩, ⟨#[1, 0, 2, 3, 4],
    #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
]

theorem actionsOK30 : compactStabilizer (255 : ActiveMask 3) = actions30 := by
  decide +kernel

theorem maskCount30 : (compactKeysOfMask (255 : ActiveMask 3)
    (compactStabilizer (255 : ActiveMask 3))).length = 246 := by
  rw [actionsOK30, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 247, in enumeration order. -/
def actions31 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩,
  ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
]

theorem actionsOK31 : compactStabilizer (495 : ActiveMask 3) = actions31 := by
  decide +kernel

theorem maskCount31 : (compactKeysOfMask (495 : ActiveMask 3)
    (compactStabilizer (495 : ActiveMask 3))).length = 121 := by
  rw [actionsOK31, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 3 of the active mask enumeration, in canonical order. -/
def maskPart3 : List (ActiveMask 3) := [191, 207, 220, 221, 223, 254, 255, 495]
/-- Part 3 of the canonical pattern counts, in the corresponding mask order. -/
def countPart3 : List Nat := [144, 93, 39, 233, 304, 185, 246, 121]

theorem partCheck3 : maskPart3.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart3 := by
  simp only [maskPart3, countPart3, List.map_cons, List.map_nil, maskCount24, maskCount25,
    maskCount26, maskCount27, maskCount28, maskCount29, maskCount30, maskCount31]

end EN.Certificate.ReplayCompact.Counts5
end
end

/- EN.Certificate.ReplayCompact.Counts5Part004 -/
section
namespace EN.Certificate.ReplayCompact.Counts5

/-- The automorphisms of the active graph with mask 254, in enumeration order. -/
def actions32 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩,
  ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩, ⟨#[1, 2, 0, 3, 4],
    #[2, 0, 1, 3, 4]⟩, ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩,
  ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩, ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩, ⟨#[2, 0, 1, 3, 4],
    #[1, 2, 0, 3, 4]⟩, ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩
]

theorem actionsOK32 : compactStabilizer (511 : ActiveMask 3) = actions32 := by
  decide +kernel

theorem maskCount32 : (compactKeysOfMask (511 : ActiveMask 3)
    (compactStabilizer (511 : ActiveMask 3))).length = 118 := by
  rw [actionsOK32, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 255, in enumeration order. -/
def actions33 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩, ⟨#[0, 1, 3, 2, 4],
    #[0, 1, 3, 2, 4]⟩, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩,
  ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩, ⟨#[0, 2, 1, 3, 4],
    #[0, 2, 1, 3, 4]⟩, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩,
  ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩, ⟨#[0, 2, 4, 3, 1],
    #[0, 4, 1, 3, 2]⟩, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩,
  ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩, ⟨#[0, 3, 1, 2, 4],
    #[0, 2, 3, 1, 4]⟩, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩,
  ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩, ⟨#[0, 4, 2, 3, 1],
    #[0, 4, 2, 3, 1]⟩, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩,
  ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩, ⟨#[0, 4, 1, 3, 2],
    #[0, 2, 4, 3, 1]⟩, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩,
  ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩, ⟨#[1, 0, 3, 2, 4],
    #[1, 0, 3, 2, 4]⟩, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩,
  ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩, ⟨#[1, 2, 0, 3, 4],
    #[2, 0, 1, 3, 4]⟩, ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩,
  ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩, ⟨#[1, 2, 4, 3, 0],
    #[4, 0, 1, 3, 2]⟩, ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩,
  ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩, ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩, ⟨#[1, 3, 0, 2, 4],
    #[2, 0, 3, 1, 4]⟩, ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩,
  ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩, ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩, ⟨#[1, 4, 2, 3, 0],
    #[4, 0, 2, 3, 1]⟩, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩,
  ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩, ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩, ⟨#[1, 4, 0, 3, 2],
    #[2, 0, 4, 3, 1]⟩, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩,
  ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩, ⟨#[2, 1, 0, 4, 3], #[2, 1, 0, 4, 3]⟩, ⟨#[2, 1, 3, 0, 4],
    #[3, 1, 0, 2, 4]⟩, ⟨#[2, 1, 3, 4, 0], #[4, 1, 0, 2, 3]⟩,
  ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩, ⟨#[2, 0, 1, 3, 4],
    #[1, 2, 0, 3, 4]⟩, ⟨#[2, 0, 1, 4, 3], #[1, 2, 0, 4, 3]⟩,
  ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩, ⟨#[2, 0, 3, 4, 1], #[1, 4, 0, 2, 3]⟩, ⟨#[2, 0, 4, 3, 1],
    #[1, 4, 0, 3, 2]⟩, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩,
  ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩, ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩, ⟨#[2, 3, 1, 0, 4],
    #[3, 2, 0, 1, 4]⟩, ⟨#[2, 3, 1, 4, 0], #[4, 2, 0, 1, 3]⟩,
  ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩, ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩, ⟨#[2, 4, 0, 3, 1],
    #[2, 4, 0, 3, 1]⟩, ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩,
  ⟨#[2, 4, 3, 0, 1], #[3, 4, 0, 2, 1]⟩, ⟨#[2, 4, 3, 1, 0], #[4, 3, 0, 2, 1]⟩, ⟨#[2, 4, 1, 3, 0],
    #[4, 2, 0, 3, 1]⟩, ⟨#[2, 4, 1, 0, 3], #[3, 2, 0, 4, 1]⟩,
  ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩, ⟨#[3, 1, 2, 4, 0], #[4, 1, 2, 0, 3]⟩, ⟨#[3, 1, 0, 2, 4],
    #[2, 1, 3, 0, 4]⟩, ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩,
  ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩, ⟨#[3, 2, 1, 0, 4],
    #[3, 2, 1, 0, 4]⟩, ⟨#[3, 2, 1, 4, 0], #[4, 2, 1, 0, 3]⟩,
  ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩, ⟨#[3, 2, 0, 4, 1], #[2, 4, 1, 0, 3]⟩, ⟨#[3, 2, 4, 0, 1],
    #[3, 4, 1, 0, 2]⟩, ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩,
  ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩, ⟨#[3, 0, 2, 4, 1], #[1, 4, 2, 0, 3]⟩, ⟨#[3, 0, 1, 2, 4],
    #[1, 2, 3, 0, 4]⟩, ⟨#[3, 0, 1, 4, 2], #[1, 2, 4, 0, 3]⟩,
  ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩, ⟨#[3, 4, 2, 0, 1],
    #[3, 4, 2, 0, 1]⟩, ⟨#[3, 4, 2, 1, 0], #[4, 3, 2, 0, 1]⟩,
  ⟨#[3, 4, 0, 2, 1], #[2, 4, 3, 0, 1]⟩, ⟨#[3, 4, 0, 1, 2], #[2, 3, 4, 0, 1]⟩, ⟨#[3, 4, 1, 0, 2],
    #[3, 2, 4, 0, 1]⟩, ⟨#[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1]⟩,
  ⟨#[4, 1, 2, 3, 0], #[4, 1, 2, 3, 0]⟩, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩, ⟨#[4, 1, 3, 2, 0],
    #[4, 1, 3, 2, 0]⟩, ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0]⟩,
  ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩, ⟨#[4, 1, 0, 2, 3], #[2, 1, 3, 4, 0]⟩, ⟨#[4, 2, 1, 3, 0],
    #[4, 2, 1, 3, 0]⟩, ⟨#[4, 2, 1, 0, 3], #[3, 2, 1, 4, 0]⟩,
  ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩, ⟨#[4, 2, 0, 3, 1],
    #[2, 4, 1, 3, 0]⟩, ⟨#[4, 2, 0, 1, 3], #[2, 3, 1, 4, 0]⟩,
  ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩, ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩, ⟨#[4, 3, 1, 2, 0],
    #[4, 2, 3, 1, 0]⟩, ⟨#[4, 3, 1, 0, 2], #[3, 2, 4, 1, 0]⟩,
  ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩, ⟨#[4, 3, 0, 2, 1], #[2, 4, 3, 1, 0]⟩, ⟨#[4, 0, 2, 3, 1],
    #[1, 4, 2, 3, 0]⟩, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩,
  ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩, ⟨#[4, 0, 1, 3, 2],
    #[1, 2, 4, 3, 0]⟩, ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
]

theorem actionsOK33 : compactStabilizer (1023 : ActiveMask 3) = actions33 := by
  decide +kernel

theorem maskCount33 : (compactKeysOfMask (1023 : ActiveMask 3)
    (compactStabilizer (1023 : ActiveMask 3))).length = 28 := by
  rw [actionsOK33, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 4 of the active mask enumeration, in canonical order. -/
def maskPart4 : List (ActiveMask 3) := [511, 1023]
/-- Part 4 of the canonical pattern counts, in the corresponding mask order. -/
def countPart4 : List Nat := [118, 28]

theorem partCheck4 : maskPart4.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart4 := by
  simp only [maskPart4, countPart4, List.map_cons, List.map_nil, maskCount32, maskCount33]

end EN.Certificate.ReplayCompact.Counts5
end

/- EN.Certificate.ReplayCompact.Counts6Part000 -/
section
/- EN.Certificate.ReplayCompact.Counts6Part000 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount0 : (compactKeysOfMask (0 : ActiveMask 4)
    (compactStabilizer (0 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount1 : (compactKeysOfMask (1 : ActiveMask 4)
    (compactStabilizer (1 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount2 : (compactKeysOfMask (3 : ActiveMask 4)
    (compactStabilizer (3 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount3 : (compactKeysOfMask (7 : ActiveMask 4)
    (compactStabilizer (7 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount4 : (compactKeysOfMask (15 : ActiveMask 4)
    (compactStabilizer (15 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 31, in enumeration order. -/
def actions5 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩, ⟨#[0,
    1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩, ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩, ⟨#[0,
    1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩, ⟨#[0,
    1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩, ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩,
  ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩, ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩, ⟨#[0,
    1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩, ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩, ⟨#[0,
    2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩,
  ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩, ⟨#[0,
    2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩,
  ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩, ⟨#[0,
    2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩, ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩,
  ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩, ⟨#[0,
    2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩, ⟨#[0, 2, 4, 1, 5, 3], #[0, 3, 1, 5, 2, 4]⟩,
  ⟨#[0, 2, 4, 5, 1, 3], #[0, 4, 1, 5, 2, 3]⟩, ⟨#[0, 2, 4, 5, 3, 1], #[0, 5, 1, 4, 2, 3]⟩, ⟨#[0,
    2, 5, 3, 4, 1], #[0, 5, 1, 3, 4, 2]⟩, ⟨#[0, 2, 5, 3, 1, 4], #[0, 4, 1, 3, 5, 2]⟩,
  ⟨#[0, 2, 5, 4, 3, 1], #[0, 5, 1, 4, 3, 2]⟩, ⟨#[0, 2, 5, 4, 1, 3], #[0, 4, 1, 5, 3, 2]⟩, ⟨#[0,
    2, 5, 1, 4, 3], #[0, 3, 1, 5, 4, 2]⟩, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩,
  ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩, ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩, ⟨#[0,
    3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩,
  ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩, ⟨#[0, 3, 2, 5, 1, 4], #[0, 4, 2, 1, 5, 3]⟩, ⟨#[0,
    3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩,
  ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩, ⟨#[0, 3, 1, 4, 5, 2], #[0, 2, 5, 1, 3, 4]⟩, ⟨#[0,
    3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩,
  ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩, ⟨#[0, 3, 4, 1, 5, 2], #[0, 3, 5, 1, 2, 4]⟩, ⟨#[0,
    3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩, ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩,
  ⟨#[0, 3, 4, 5, 2, 1], #[0, 5, 4, 1, 2, 3]⟩, ⟨#[0, 3, 4, 5, 1, 2], #[0, 4, 5, 1, 2, 3]⟩, ⟨#[0,
    3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩, ⟨#[0, 3, 5, 1, 2, 4], #[0, 3, 4, 1, 5, 2]⟩,
  ⟨#[0, 3, 5, 4, 1, 2], #[0, 4, 5, 1, 3, 2]⟩, ⟨#[0, 3, 5, 4, 2, 1], #[0, 5, 4, 1, 3, 2]⟩, ⟨#[0,
    3, 5, 2, 4, 1], #[0, 5, 3, 1, 4, 2]⟩, ⟨#[0, 3, 5, 2, 1, 4], #[0, 4, 3, 1, 5, 2]⟩,
  ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩, ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩, ⟨#[0,
    4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩, ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩,
  ⟨#[0, 4, 2, 5, 1, 3], #[0, 4, 2, 5, 1, 3]⟩, ⟨#[0, 4, 2, 5, 3, 1], #[0, 5, 2, 4, 1, 3]⟩, ⟨#[0,
    4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩, ⟨#[0, 4, 3, 2, 5, 1], #[0, 5, 3, 2, 1, 4]⟩,
  ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩, ⟨#[0, 4, 3, 1, 5, 2], #[0, 3, 5, 2, 1, 4]⟩, ⟨#[0,
    4, 3, 5, 1, 2], #[0, 4, 5, 2, 1, 3]⟩, ⟨#[0, 4, 3, 5, 2, 1], #[0, 5, 4, 2, 1, 3]⟩,
  ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩, ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩, ⟨#[0,
    4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩, ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩,
  ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩, ⟨#[0,
    4, 5, 3, 1, 2], #[0, 4, 5, 3, 1, 2]⟩, ⟨#[0, 4, 5, 3, 2, 1], #[0, 5, 4, 3, 1, 2]⟩,
  ⟨#[0, 4, 5, 1, 3, 2], #[0, 3, 5, 4, 1, 2]⟩, ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩, ⟨#[0,
    4, 5, 2, 1, 3], #[0, 4, 3, 5, 1, 2]⟩, ⟨#[0, 4, 5, 2, 3, 1], #[0, 5, 3, 4, 1, 2]⟩,
  ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩, ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩, ⟨#[0,
    5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩, ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩,
  ⟨#[0, 5, 2, 1, 4, 3], #[0, 3, 2, 5, 4, 1]⟩, ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩, ⟨#[0,
    5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩, ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩,
  ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩, ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩, ⟨#[0,
    5, 3, 1, 4, 2], #[0, 3, 5, 2, 4, 1]⟩, ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩,
  ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩, ⟨#[0, 5, 4, 3, 1, 2], #[0, 4, 5, 3, 2, 1]⟩, ⟨#[0,
    5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩, ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩,
  ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩, ⟨#[0, 5, 4, 1, 3, 2], #[0, 3, 5, 4, 2, 1]⟩, ⟨#[0,
    5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩, ⟨#[0, 5, 1, 3, 2, 4], #[0, 2, 4, 3, 5, 1]⟩,
  ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩, ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩, ⟨#[0,
    5, 1, 2, 4, 3], #[0, 2, 3, 5, 4, 1]⟩, ⟨#[0, 5, 1, 2, 3, 4], #[0, 2, 3, 4, 5, 1]⟩
]

theorem actionsOK5 : compactStabilizer (31 : ActiveMask 4) = actions5 := by
  decide +kernel

theorem maskCount5 : (compactKeysOfMask (31 : ActiveMask 4)
    (compactStabilizer (31 : ActiveMask 4))).length = 8 := by
  rw [actionsOK5, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount6 : (compactKeysOfMask (35 : ActiveMask 4)
    (compactStabilizer (35 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount7 : (compactKeysOfMask (36 : ActiveMask 4)
    (compactStabilizer (36 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- Part 0 of the active mask enumeration, in canonical order. -/
def maskPart0 : List (ActiveMask 4) := [0, 1, 3, 7, 15, 31, 35, 36]
/-- Part 0 of the canonical pattern counts, in the corresponding mask order. -/
def countPart0 : List Nat := [0, 0, 0, 0, 0, 8, 0, 0]

theorem partCheck0 : maskPart0.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart0 := by
  simp only [maskPart0, countPart0, List.map_cons, List.map_nil, maskCount0, maskCount1,
    maskCount2, maskCount3, maskCount4, maskCount5, maskCount6, maskCount7]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part001 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount8 : (compactKeysOfMask (37 : ActiveMask 4)
    (compactStabilizer (37 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount9 : (compactKeysOfMask (39 : ActiveMask 4)
    (compactStabilizer (39 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount10 : (compactKeysOfMask (44 : ActiveMask 4)
    (compactStabilizer (44 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount11 : (compactKeysOfMask (45 : ActiveMask 4)
    (compactStabilizer (45 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount12 : (compactKeysOfMask (47 : ActiveMask 4)
    (compactStabilizer (47 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount13 : (compactKeysOfMask (60 : ActiveMask 4)
    (compactStabilizer (60 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 61, in enumeration order. -/
def actions14 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩
]

theorem actionsOK14 : compactStabilizer (61 : ActiveMask 4) = actions14 := by
  decide +kernel

theorem maskCount14 : (compactKeysOfMask (61 : ActiveMask 4)
    (compactStabilizer (61 : ActiveMask 4))).length = 39 := by
  rw [actionsOK14, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 63, in enumeration order. -/
def actions15 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩, ⟨#[0,
    2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩, ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩, ⟨#[0,
    2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
]

theorem actionsOK15 : compactStabilizer (63 : ActiveMask 4) = actions15 := by
  decide +kernel

theorem maskCount15 : (compactKeysOfMask (63 : ActiveMask 4)
    (compactStabilizer (63 : ActiveMask 4))).length = 39 := by
  rw [actionsOK15, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 1 of the active mask enumeration, in canonical order. -/
def maskPart1 : List (ActiveMask 4) := [37, 39, 44, 45, 47, 60, 61, 63]
/-- Part 1 of the canonical pattern counts, in the corresponding mask order. -/
def countPart1 : List Nat := [0, 0, 0, 0, 0, 0, 39, 39]

theorem partCheck1 : maskPart1.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart1 := by
  simp only [maskPart1, countPart1, List.map_cons, List.map_nil, maskCount8, maskCount9,
    maskCount10, maskCount11, maskCount12, maskCount13, maskCount14, maskCount15]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part002 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount16 : (compactKeysOfMask (102 : ActiveMask 4)
    (compactStabilizer (102 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount17 : (compactKeysOfMask (103 : ActiveMask 4)
    (compactStabilizer (103 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount18 : (compactKeysOfMask (106 : ActiveMask 4)
    (compactStabilizer (106 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount19 : (compactKeysOfMask (107 : ActiveMask 4)
    (compactStabilizer (107 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount20 : (compactKeysOfMask (110 : ActiveMask 4)
    (compactStabilizer (110 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount21 : (compactKeysOfMask (111 : ActiveMask 4)
    (compactStabilizer (111 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount22 : (compactKeysOfMask (120 : ActiveMask 4)
    (compactStabilizer (120 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 121, in enumeration order. -/
def actions23 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩, ⟨#[1,
    0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
]

theorem actionsOK23 : compactStabilizer (121 : ActiveMask 4) = actions23 := by
  decide +kernel

theorem maskCount23 : (compactKeysOfMask (121 : ActiveMask 4)
    (compactStabilizer (121 : ActiveMask 4))).length = 24 := by
  rw [actionsOK23, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 2 of the active mask enumeration, in canonical order. -/
def maskPart2 : List (ActiveMask 4) := [102, 103, 106, 107, 110, 111, 120, 121]
/-- Part 2 of the canonical pattern counts, in the corresponding mask order. -/
def countPart2 : List Nat := [0, 0, 0, 0, 0, 0, 0, 24]

theorem partCheck2 : maskPart2.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart2 := by
  simp only [maskPart2, countPart2, List.map_cons, List.map_nil, maskCount16, maskCount17,
    maskCount18, maskCount19, maskCount20, maskCount21, maskCount22, maskCount23]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part003 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 122, in enumeration order. -/
def actions24 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK24 : compactStabilizer (122 : ActiveMask 4) = actions24 := by
  decide +kernel

theorem maskCount24 : (compactKeysOfMask (122 : ActiveMask 4)
    (compactStabilizer (122 : ActiveMask 4))).length = 70 := by
  rw [actionsOK24, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 123, in enumeration order. -/
def actions25 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK25 : compactStabilizer (123 : ActiveMask 4) = actions25 := by
  decide +kernel

theorem maskCount25 : (compactKeysOfMask (123 : ActiveMask 4)
    (compactStabilizer (123 : ActiveMask 4))).length = 101 := by
  rw [actionsOK25, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 126, in enumeration order. -/
def actions26 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
]

theorem actionsOK26 : compactStabilizer (126 : ActiveMask 4) = actions26 := by
  decide +kernel

theorem maskCount26 : (compactKeysOfMask (126 : ActiveMask 4)
    (compactStabilizer (126 : ActiveMask 4))).length = 59 := by
  rw [actionsOK26, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 127, in enumeration order. -/
def actions27 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
]

theorem actionsOK27 : compactStabilizer (127 : ActiveMask 4) = actions27 := by
  decide +kernel

theorem maskCount27 : (compactKeysOfMask (127 : ActiveMask 4)
    (compactStabilizer (127 : ActiveMask 4))).length = 82 := by
  rw [actionsOK27, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount28 : (compactKeysOfMask (238 : ActiveMask 4)
    (compactStabilizer (238 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount29 : (compactKeysOfMask (239 : ActiveMask 4)
    (compactStabilizer (239 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 246, in enumeration order. -/
def actions30 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[1,
    0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK30 : compactStabilizer (246 : ActiveMask 4) = actions30 := by
  decide +kernel

theorem maskCount30 : (compactKeysOfMask (246 : ActiveMask 4)
    (compactStabilizer (246 : ActiveMask 4))).length = 46 := by
  rw [actionsOK30, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 247, in enumeration order. -/
def actions31 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[1,
    0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK31 : compactStabilizer (247 : ActiveMask 4) = actions31 := by
  decide +kernel

theorem maskCount31 : (compactKeysOfMask (247 : ActiveMask 4)
    (compactStabilizer (247 : ActiveMask 4))).length = 63 := by
  rw [actionsOK31, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 3 of the active mask enumeration, in canonical order. -/
def maskPart3 : List (ActiveMask 4) := [122, 123, 126, 127, 238, 239, 246, 247]
/-- Part 3 of the canonical pattern counts, in the corresponding mask order. -/
def countPart3 : List Nat := [70, 101, 59, 82, 0, 0, 46, 63]

theorem partCheck3 : maskPart3.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart3 := by
  simp only [maskPart3, countPart3, List.map_cons, List.map_nil, maskCount24, maskCount25,
    maskCount26, maskCount27, maskCount28, maskCount29, maskCount30, maskCount31]

end EN.Certificate.ReplayCompact.Counts6
end
end

/- EN.Certificate.ReplayCompact.Counts6Part004 -/
section
/- EN.Certificate.ReplayCompact.Counts6Part004 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 254, in enumeration order. -/
def actions32 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
]

theorem actionsOK32 : compactStabilizer (254 : ActiveMask 4) = actions32 := by
  decide +kernel

theorem maskCount32 : (compactKeysOfMask (254 : ActiveMask 4)
    (compactStabilizer (254 : ActiveMask 4))).length = 54 := by
  rw [actionsOK32, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 255, in enumeration order. -/
def actions33 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
]

theorem actionsOK33 : compactStabilizer (255 : ActiveMask 4) = actions33 := by
  decide +kernel

theorem maskCount33 : (compactKeysOfMask (255 : ActiveMask 4)
    (compactStabilizer (255 : ActiveMask 4))).length = 76 := by
  rw [actionsOK33, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 510, in enumeration order. -/
def actions34 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩, ⟨#[0,
    1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩, ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩, ⟨#[0,
    1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩, ⟨#[0,
    1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩, ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩,
  ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩, ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩, ⟨#[0,
    1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩, ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1,
    0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩, ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩, ⟨#[1,
    0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩, ⟨#[1,
    0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩, ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩,
  ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩, ⟨#[1,
    0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩, ⟨#[1,
    0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩, ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩,
  ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩, ⟨#[1,
    0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩, ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
]

theorem actionsOK34 : compactStabilizer (510 : ActiveMask 4) = actions34 := by
  decide +kernel

theorem maskCount34 : (compactKeysOfMask (510 : ActiveMask 4)
    (compactStabilizer (510 : ActiveMask 4))).length = 18 := by
  rw [actionsOK34, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 511, in enumeration order. -/
def actions35 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩, ⟨#[0,
    1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩, ⟨#[0, 1, 3, 5, 2, 4], #[0, 1, 4, 2, 5, 3]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩, ⟨#[0,
    1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩, ⟨#[0,
    1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩, ⟨#[0, 1, 5, 3, 2, 4], #[0, 1, 4, 3, 5, 2]⟩,
  ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩, ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩, ⟨#[0,
    1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩, ⟨#[0, 1, 5, 2, 3, 4], #[0, 1, 3, 4, 5, 2]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1,
    0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩, ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩, ⟨#[1,
    0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 3, 4, 2, 5], #[1, 0, 4, 2, 3, 5]⟩, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩, ⟨#[1,
    0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩, ⟨#[1, 0, 3, 5, 2, 4], #[1, 0, 4, 2, 5, 3]⟩,
  ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩, ⟨#[1,
    0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩, ⟨#[1,
    0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩, ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩,
  ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩, ⟨#[1,
    0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩, ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
]

theorem actionsOK35 : compactStabilizer (511 : ActiveMask 4) = actions35 := by
  decide +kernel

theorem maskCount35 : (compactKeysOfMask (511 : ActiveMask 4)
    (compactStabilizer (511 : ActiveMask 4))).length = 26 := by
  rw [actionsOK35, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount36 : (compactKeysOfMask (615 : ActiveMask 4)
    (compactStabilizer (615 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount37 : (compactKeysOfMask (616 : ActiveMask 4)
    (compactStabilizer (616 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount38 : (compactKeysOfMask (617 : ActiveMask 4)
    (compactStabilizer (617 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount39 : (compactKeysOfMask (619 : ActiveMask 4)
    (compactStabilizer (619 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- Part 4 of the active mask enumeration, in canonical order. -/
def maskPart4 : List (ActiveMask 4) := [254, 255, 510, 511, 615, 616, 617, 619]
/-- Part 4 of the canonical pattern counts, in the corresponding mask order. -/
def countPart4 : List Nat := [54, 76, 18, 26, 0, 0, 0, 0]

theorem partCheck4 : maskPart4.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart4 := by
  simp only [maskPart4, countPart4, List.map_cons, List.map_nil, maskCount32, maskCount33,
    maskCount34, maskCount35, maskCount36, maskCount37, maskCount38, maskCount39]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part005 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

theorem maskCount40 : (compactKeysOfMask (623 : ActiveMask 4)
    (compactStabilizer (623 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount41 : (compactKeysOfMask (632 : ActiveMask 4)
    (compactStabilizer (632 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 633, in enumeration order. -/
def actions42 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
]

theorem actionsOK42 : compactStabilizer (633 : ActiveMask 4) = actions42 := by
  decide +kernel

theorem maskCount42 : (compactKeysOfMask (633 : ActiveMask 4)
    (compactStabilizer (633 : ActiveMask 4))).length = 68 := by
  rw [actionsOK42, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 635, in enumeration order. -/
def actions43 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
]

theorem actionsOK43 : compactStabilizer (635 : ActiveMask 4) = actions43 := by
  decide +kernel

theorem maskCount43 : (compactKeysOfMask (635 : ActiveMask 4)
    (compactStabilizer (635 : ActiveMask 4))).length = 82 := by
  rw [actionsOK43, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 639, in enumeration order. -/
def actions44 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩, ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩, ⟨#[0,
    2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩,
  ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩, ⟨#[0, 3, 2, 1, 5, 4], #[0, 3, 2, 1, 5, 4]⟩, ⟨#[0,
    3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
]

theorem actionsOK44 : compactStabilizer (639 : ActiveMask 4) = actions44 := by
  decide +kernel

theorem maskCount44 : (compactKeysOfMask (639 : ActiveMask 4)
    (compactStabilizer (639 : ActiveMask 4))).length = 52 := by
  rw [actionsOK44, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount45 : (compactKeysOfMask (655 : ActiveMask 4)
    (compactStabilizer (655 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount46 : (compactKeysOfMask (656 : ActiveMask 4)
    (compactStabilizer (656 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount47 : (compactKeysOfMask (657 : ActiveMask 4)
    (compactStabilizer (657 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- Part 5 of the active mask enumeration, in canonical order. -/
def maskPart5 : List (ActiveMask 4) := [623, 632, 633, 635, 639, 655, 656, 657]
/-- Part 5 of the canonical pattern counts, in the corresponding mask order. -/
def countPart5 : List Nat := [0, 0, 68, 82, 52, 0, 0, 0]

theorem partCheck5 : maskPart5.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart5 := by
  simp only [maskPart5, countPart5, List.map_cons, List.map_nil, maskCount40, maskCount41,
    maskCount42, maskCount43, maskCount44, maskCount45, maskCount46, maskCount47]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part006 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 659, in enumeration order. -/
def actions48 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK48 : compactStabilizer (659 : ActiveMask 4) = actions48 := by
  decide +kernel

theorem maskCount48 : (compactKeysOfMask (659 : ActiveMask 4)
    (compactStabilizer (659 : ActiveMask 4))).length = 57 := by
  rw [actionsOK48, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount49 : (compactKeysOfMask (662 : ActiveMask 4)
    (compactStabilizer (662 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 663, in enumeration order. -/
def actions50 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK50 : compactStabilizer (663 : ActiveMask 4) = actions50 := by
  decide +kernel

theorem maskCount50 : (compactKeysOfMask (663 : ActiveMask 4)
    (compactStabilizer (663 : ActiveMask 4))).length = 101 := by
  rw [actionsOK50, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 671, in enumeration order. -/
def actions51 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩, ⟨#[0,
    2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩, ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩,
  ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩, ⟨#[0,
    4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩, ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
]

theorem actionsOK51 : compactStabilizer (671 : ActiveMask 4) = actions51 := by
  decide +kernel

theorem maskCount51 : (compactKeysOfMask (671 : ActiveMask 4)
    (compactStabilizer (671 : ActiveMask 4))).length = 52 := by
  rw [actionsOK51, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount52 : (compactKeysOfMask (684 : ActiveMask 4)
    (compactStabilizer (684 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount53 : (compactKeysOfMask (685 : ActiveMask 4)
    (compactStabilizer (685 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount54 : (compactKeysOfMask (687 : ActiveMask 4)
    (compactStabilizer (687 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 691, in enumeration order. -/
def actions55 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩, ⟨#[1,
    0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩, ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩,
  ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩, ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩
]

theorem actionsOK55 : compactStabilizer (691 : ActiveMask 4) = actions55 := by
  decide +kernel

theorem maskCount55 : (compactKeysOfMask (691 : ActiveMask 4)
    (compactStabilizer (691 : ActiveMask 4))).length = 32 := by
  rw [actionsOK55, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 6 of the active mask enumeration, in canonical order. -/
def maskPart6 : List (ActiveMask 4) := [659, 662, 663, 671, 684, 685, 687, 691]
/-- Part 6 of the canonical pattern counts, in the corresponding mask order. -/
def countPart6 : List Nat := [57, 0, 101, 52, 0, 0, 0, 32]

theorem partCheck6 : maskPart6.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart6 := by
  simp only [maskPart6, countPart6, List.map_cons, List.map_nil, maskCount48, maskCount49,
    maskCount50, maskCount51, maskCount52, maskCount53, maskCount54, maskCount55]

end EN.Certificate.ReplayCompact.Counts6
end

/- EN.Certificate.ReplayCompact.Counts6Part007 -/
section
namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 692, in enumeration order. -/
def actions56 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK56 : compactStabilizer (692 : ActiveMask 4) = actions56 := by
  decide +kernel

theorem maskCount56 : (compactKeysOfMask (692 : ActiveMask 4)
    (compactStabilizer (692 : ActiveMask 4))).length = 54 := by
  rw [actionsOK56, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 693, in enumeration order. -/
def actions57 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK57 : compactStabilizer (693 : ActiveMask 4) = actions57 := by
  decide +kernel

theorem maskCount57 : (compactKeysOfMask (693 : ActiveMask 4)
    (compactStabilizer (693 : ActiveMask 4))).length = 76 := by
  rw [actionsOK57, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 694, in enumeration order. -/
def actions58 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK58 : compactStabilizer (694 : ActiveMask 4) = actions58 := by
  decide +kernel

theorem maskCount58 : (compactKeysOfMask (694 : ActiveMask 4)
    (compactStabilizer (694 : ActiveMask 4))).length = 147 := by
  rw [actionsOK58, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 695, in enumeration order. -/
def actions59 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK59 : compactStabilizer (695 : ActiveMask 4) = actions59 := by
  decide +kernel

theorem maskCount59 : (compactKeysOfMask (695 : ActiveMask 4)
    (compactStabilizer (695 : ActiveMask 4))).length = 196 := by
  rw [actionsOK59, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 700, in enumeration order. -/
def actions60 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK60 : compactStabilizer (700 : ActiveMask 4) = actions60 := by
  decide +kernel

theorem maskCount60 : (compactKeysOfMask (700 : ActiveMask 4)
    (compactStabilizer (700 : ActiveMask 4))).length = 81 := by
  rw [actionsOK60, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 701, in enumeration order. -/
def actions61 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK61 : compactStabilizer (701 : ActiveMask 4) = actions61 := by
  decide +kernel

theorem maskCount61 : (compactKeysOfMask (701 : ActiveMask 4)
    (compactStabilizer (701 : ActiveMask 4))).length = 196 := by
  rw [actionsOK61, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 703, in enumeration order. -/
def actions62 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK62 : compactStabilizer (703 : ActiveMask 4) = actions62 := by
  decide +kernel

theorem maskCount62 : (compactKeysOfMask (703 : ActiveMask 4)
    (compactStabilizer (703 : ActiveMask 4))).length = 135 := by
  rw [actionsOK62, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount63 : (compactKeysOfMask (750 : ActiveMask 4)
    (compactStabilizer (750 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- Part 7 of the active mask enumeration, in canonical order. -/
def maskPart7 : List (ActiveMask 4) := [692, 693, 694, 695, 700, 701, 703, 750]
/-- Part 7 of the canonical pattern counts, in the corresponding mask order. -/
def countPart7 : List Nat := [54, 76, 147, 196, 81, 196, 135, 0]

theorem partCheck7 : maskPart7.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart7 := by
  simp only [maskPart7, countPart7, List.map_cons, List.map_nil, maskCount56, maskCount57,
    maskCount58, maskCount59, maskCount60, maskCount61, maskCount62, maskCount63]

end EN.Certificate.ReplayCompact.Counts6
end
end
