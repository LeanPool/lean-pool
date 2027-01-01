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

/- EN.Certificate.ReplayCompact.Counts7Part039 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7931, in enumeration order. -/
def actions312 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK312 : compactStabilizer (7931 : ActiveMask 5) = actions312 := by
  decide +kernel

theorem maskCount312 : (compactKeysOfMask (7931 : ActiveMask 5)
    (compactStabilizer (7931 : ActiveMask 5))).length = 27 := by
  rw [actionsOK312, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7932, in enumeration order. -/
def actions313 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK313 : compactStabilizer (7932 : ActiveMask 5) = actions313 := by
  decide +kernel

theorem maskCount313 : (compactKeysOfMask (7932 : ActiveMask 5)
    (compactStabilizer (7932 : ActiveMask 5))).length = 39 := by
  rw [actionsOK313, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7933, in enumeration order. -/
def actions314 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK314 : compactStabilizer (7933 : ActiveMask 5) = actions314 := by
  decide +kernel

theorem maskCount314 : (compactKeysOfMask (7933 : ActiveMask 5)
    (compactStabilizer (7933 : ActiveMask 5))).length = 48 := by
  rw [actionsOK314, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7934, in enumeration order. -/
def actions315 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK315 : compactStabilizer (7934 : ActiveMask 5) = actions315 := by
  decide +kernel

theorem maskCount315 : (compactKeysOfMask (7934 : ActiveMask 5)
    (compactStabilizer (7934 : ActiveMask 5))).length = 48 := by
  rw [actionsOK315, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7935, in enumeration order. -/
def actions316 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK316 : compactStabilizer (7935 : ActiveMask 5) = actions316 := by
  decide +kernel

theorem maskCount316 : (compactKeysOfMask (7935 : ActiveMask 5)
    (compactStabilizer (7935 : ActiveMask 5))).length = 58 := by
  rw [actionsOK316, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 8124, in enumeration order. -/
def actions317 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK317 : compactStabilizer (8124 : ActiveMask 5) = actions317 := by
  decide +kernel

theorem maskCount317 : (compactKeysOfMask (8124 : ActiveMask 5)
    (compactStabilizer (8124 : ActiveMask 5))).length = 15 := by
  rw [actionsOK317, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 8125, in enumeration order. -/
def actions318 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK318 : compactStabilizer (8125 : ActiveMask 5) = actions318 := by
  decide +kernel

theorem maskCount318 : (compactKeysOfMask (8125 : ActiveMask 5)
    (compactStabilizer (8125 : ActiveMask 5))).length = 19 := by
  rw [actionsOK318, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 8126, in enumeration order. -/
def actions319 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK319 : compactStabilizer (8126 : ActiveMask 5) = actions319 := by
  decide +kernel

theorem maskCount319 : (compactKeysOfMask (8126 : ActiveMask 5)
    (compactStabilizer (8126 : ActiveMask 5))).length = 30 := by
  rw [actionsOK319, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 39 of the active mask enumeration, in canonical order. -/
def maskPart39 : List (ActiveMask 5) := [7931, 7932, 7933, 7934, 7935, 8124, 8125, 8126]
/-- Part 39 of the canonical pattern counts, in the corresponding mask order. -/
def countPart39 : List Nat := [27, 39, 48, 48, 58, 15, 19, 30]

theorem partCheck39 : maskPart39.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart39 := by
  simp only [maskPart39, countPart39, List.map_cons, List.map_nil, maskCount312, maskCount313,
    maskCount314, maskCount315, maskCount316, maskCount317, maskCount318, maskCount319]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part040 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 8127, in enumeration order. -/
def actions320 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK320 : compactStabilizer (8127 : ActiveMask 5) = actions320 := by
  decide +kernel

theorem maskCount320 : (compactKeysOfMask (8127 : ActiveMask 5)
    (compactStabilizer (8127 : ActiveMask 5))).length = 37 := by
  rw [actionsOK320, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 8190, in enumeration order. -/
def actions321 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK321 : compactStabilizer (8190 : ActiveMask 5) = actions321 := by
  decide +kernel

theorem maskCount321 : (compactKeysOfMask (8190 : ActiveMask 5)
    (compactStabilizer (8190 : ActiveMask 5))).length = 22 := by
  rw [actionsOK321, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 8191, in enumeration order. -/
def actions322 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK322 : compactStabilizer (8191 : ActiveMask 5) = actions322 := by
  decide +kernel

theorem maskCount322 : (compactKeysOfMask (8191 : ActiveMask 5)
    (compactStabilizer (8191 : ActiveMask 5))).length = 27 := by
  rw [actionsOK322, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount323 : (compactKeysOfMask (15260 : ActiveMask 5)
    (compactStabilizer (15260 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount324 : (compactKeysOfMask (15261 : ActiveMask 5)
    (compactStabilizer (15261 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount325 : (compactKeysOfMask (15263 : ActiveMask 5)
    (compactStabilizer (15263 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 15276, in enumeration order. -/
def actions326 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1,
    4, 3, 5, 6]⟩
]

theorem actionsOK326 : compactStabilizer (15276 : ActiveMask 5) = actions326 := by
  decide +kernel

theorem maskCount326 : (compactKeysOfMask (15276 : ActiveMask 5)
    (compactStabilizer (15276 : ActiveMask 5))).length = 17 := by
  rw [actionsOK326, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15277, in enumeration order. -/
def actions327 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK327 : compactStabilizer (15277 : ActiveMask 5) = actions327 := by
  decide +kernel

theorem maskCount327 : (compactKeysOfMask (15277 : ActiveMask 5)
    (compactStabilizer (15277 : ActiveMask 5))).length = 34 := by
  rw [actionsOK327, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 40 of the active mask enumeration, in canonical order. -/
def maskPart40 : List (ActiveMask 5) := [8127, 8190, 8191, 15260, 15261, 15263, 15276, 15277]
/-- Part 40 of the canonical pattern counts, in the corresponding mask order. -/
def countPart40 : List Nat := [37, 22, 27, 0, 0, 0, 17, 34]

theorem partCheck40 : maskPart40.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart40 := by
  simp only [maskPart40, countPart40, List.map_cons, List.map_nil, maskCount320, maskCount321,
    maskCount322, maskCount323, maskCount324, maskCount325, maskCount326, maskCount327]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part041 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 15279, in enumeration order. -/
def actions328 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1,
    4, 3, 5, 6]⟩
]

theorem actionsOK328 : compactStabilizer (15279 : ActiveMask 5) = actions328 := by
  decide +kernel

theorem maskCount328 : (compactKeysOfMask (15279 : ActiveMask 5)
    (compactStabilizer (15279 : ActiveMask 5))).length = 25 := by
  rw [actionsOK328, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15292, in enumeration order. -/
def actions329 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    3, 5, 4, 6]⟩,
  ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4,
    6]⟩, ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩, ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1,
    4, 5, 3, 6]⟩
]

theorem actionsOK329 : compactStabilizer (15292 : ActiveMask 5) = actions329 := by
  decide +kernel

theorem maskCount329 : (compactKeysOfMask (15292 : ActiveMask 5)
    (compactStabilizer (15292 : ActiveMask 5))).length = 11 := by
  rw [actionsOK329, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15293, in enumeration order. -/
def actions330 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
]

theorem actionsOK330 : compactStabilizer (15293 : ActiveMask 5) = actions330 := by
  decide +kernel

theorem maskCount330 : (compactKeysOfMask (15293 : ActiveMask 5)
    (compactStabilizer (15293 : ActiveMask 5))).length = 21 := by
  rw [actionsOK330, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15295, in enumeration order. -/
def actions331 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    3, 5, 4, 6]⟩,
  ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4,
    6]⟩, ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩, ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1,
    4, 5, 3, 6]⟩
]

theorem actionsOK331 : compactStabilizer (15295 : ActiveMask 5) = actions331 := by
  decide +kernel

theorem maskCount331 : (compactKeysOfMask (15295 : ActiveMask 5)
    (compactStabilizer (15295 : ActiveMask 5))).length = 17 := by
  rw [actionsOK331, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount332 : (compactKeysOfMask (15327 : ActiveMask 5)
    (compactStabilizer (15327 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 15340, in enumeration order. -/
def actions333 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1,
    4, 3, 5, 6]⟩
]

theorem actionsOK333 : compactStabilizer (15340 : ActiveMask 5) = actions333 := by
  decide +kernel

theorem maskCount333 : (compactKeysOfMask (15340 : ActiveMask 5)
    (compactStabilizer (15340 : ActiveMask 5))).length = 22 := by
  rw [actionsOK333, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15341, in enumeration order. -/
def actions334 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK334 : compactStabilizer (15341 : ActiveMask 5) = actions334 := by
  decide +kernel

theorem maskCount334 : (compactKeysOfMask (15341 : ActiveMask 5)
    (compactStabilizer (15341 : ActiveMask 5))).length = 42 := by
  rw [actionsOK334, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15343, in enumeration order. -/
def actions335 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1,
    4, 3, 5, 6]⟩
]

theorem actionsOK335 : compactStabilizer (15343 : ActiveMask 5) = actions335 := by
  decide +kernel

theorem maskCount335 : (compactKeysOfMask (15343 : ActiveMask 5)
    (compactStabilizer (15343 : ActiveMask 5))).length = 31 := by
  rw [actionsOK335, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 41 of the active mask enumeration, in canonical order. -/
def maskPart41 : List (ActiveMask 5) := [15279, 15292, 15293, 15295, 15327, 15340, 15341, 15343]
/-- Part 41 of the canonical pattern counts, in the corresponding mask order. -/
def countPart41 : List Nat := [25, 11, 21, 17, 0, 22, 42, 31]

theorem partCheck41 : maskPart41.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart41 := by
  simp only [maskPart41, countPart41, List.map_cons, List.map_nil, maskCount328, maskCount329,
    maskCount330, maskCount331, maskCount332, maskCount333, maskCount334, maskCount335]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part042 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 15356, in enumeration order. -/
def actions336 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    3, 5, 4, 6]⟩,
  ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4,
    6]⟩, ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩, ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1,
    4, 5, 3, 6]⟩
]

theorem actionsOK336 : compactStabilizer (15356 : ActiveMask 5) = actions336 := by
  decide +kernel

theorem maskCount336 : (compactKeysOfMask (15356 : ActiveMask 5)
    (compactStabilizer (15356 : ActiveMask 5))).length = 15 := by
  rw [actionsOK336, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15357, in enumeration order. -/
def actions337 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
]

theorem actionsOK337 : compactStabilizer (15357 : ActiveMask 5) = actions337 := by
  decide +kernel

theorem maskCount337 : (compactKeysOfMask (15357 : ActiveMask 5)
    (compactStabilizer (15357 : ActiveMask 5))).length = 27 := by
  rw [actionsOK337, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15359, in enumeration order. -/
def actions338 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    3, 5, 4, 6]⟩,
  ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4,
    6]⟩, ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩, ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1,
    4, 5, 3, 6]⟩
]

theorem actionsOK338 : compactStabilizer (15359 : ActiveMask 5) = actions338 := by
  decide +kernel

theorem maskCount338 : (compactKeysOfMask (15359 : ActiveMask 5)
    (compactStabilizer (15359 : ActiveMask 5))).length = 22 := by
  rw [actionsOK338, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15796, in enumeration order. -/
def actions339 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 2, 0, 3, 5, 6, 4], #[2, 0, 1,
    3, 6, 4, 5]⟩,
  ⟨#[2, 1, 0, 3, 6, 5, 4], #[2, 1, 0, 3, 6, 5, 4]⟩, ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6, 4]⟩
]

theorem actionsOK339 : compactStabilizer (15796 : ActiveMask 5) = actions339 := by
  decide +kernel

theorem maskCount339 : (compactKeysOfMask (15796 : ActiveMask 5)
    (compactStabilizer (15796 : ActiveMask 5))).length = 10 := by
  rw [actionsOK339, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15797, in enumeration order. -/
def actions340 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK340 : compactStabilizer (15797 : ActiveMask 5) = actions340 := by
  decide +kernel

theorem maskCount340 : (compactKeysOfMask (15797 : ActiveMask 5)
    (compactStabilizer (15797 : ActiveMask 5))).length = 31 := by
  rw [actionsOK340, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15799, in enumeration order. -/
def actions341 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
]

theorem actionsOK341 : compactStabilizer (15799 : ActiveMask 5) = actions341 := by
  decide +kernel

theorem maskCount341 : (compactKeysOfMask (15799 : ActiveMask 5)
    (compactStabilizer (15799 : ActiveMask 5))).length = 36 := by
  rw [actionsOK341, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15804, in enumeration order. -/
def actions342 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK342 : compactStabilizer (15804 : ActiveMask 5) = actions342 := by
  decide +kernel

theorem maskCount342 : (compactKeysOfMask (15804 : ActiveMask 5)
    (compactStabilizer (15804 : ActiveMask 5))).length = 20 := by
  rw [actionsOK342, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15805, in enumeration order. -/
def actions343 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK343 : compactStabilizer (15805 : ActiveMask 5) = actions343 := by
  decide +kernel

theorem maskCount343 : (compactKeysOfMask (15805 : ActiveMask 5)
    (compactStabilizer (15805 : ActiveMask 5))).length = 42 := by
  rw [actionsOK343, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 42 of the active mask enumeration, in canonical order. -/
def maskPart42 : List (ActiveMask 5) := [15356, 15357, 15359, 15796, 15797, 15799, 15804, 15805]
/-- Part 42 of the canonical pattern counts, in the corresponding mask order. -/
def countPart42 : List Nat := [15, 27, 22, 10, 31, 36, 20, 42]

theorem partCheck42 : maskPart42.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart42 := by
  simp only [maskPart42, countPart42, List.map_cons, List.map_nil, maskCount336, maskCount337,
    maskCount338, maskCount339, maskCount340, maskCount341, maskCount342, maskCount343]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part043 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 15807, in enumeration order. -/
def actions344 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK344 : compactStabilizer (15807 : ActiveMask 5) = actions344 := by
  decide +kernel

theorem maskCount344 : (compactKeysOfMask (15807 : ActiveMask 5)
    (compactStabilizer (15807 : ActiveMask 5))).length = 29 := by
  rw [actionsOK344, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15863, in enumeration order. -/
def actions345 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 2, 0, 3, 5, 6, 4], #[2, 0, 1,
    3, 6, 4, 5]⟩,
  ⟨#[2, 1, 0, 3, 6, 5, 4], #[2, 1, 0, 3, 6, 5, 4]⟩, ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6, 4]⟩
]

theorem actionsOK345 : compactStabilizer (15863 : ActiveMask 5) = actions345 := by
  decide +kernel

theorem maskCount345 : (compactKeysOfMask (15863 : ActiveMask 5)
    (compactStabilizer (15863 : ActiveMask 5))).length = 17 := by
  rw [actionsOK345, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15868, in enumeration order. -/
def actions346 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK346 : compactStabilizer (15868 : ActiveMask 5) = actions346 := by
  decide +kernel

theorem maskCount346 : (compactKeysOfMask (15868 : ActiveMask 5)
    (compactStabilizer (15868 : ActiveMask 5))).length = 25 := by
  rw [actionsOK346, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15869, in enumeration order. -/
def actions347 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK347 : compactStabilizer (15869 : ActiveMask 5) = actions347 := by
  decide +kernel

theorem maskCount347 : (compactKeysOfMask (15869 : ActiveMask 5)
    (compactStabilizer (15869 : ActiveMask 5))).length = 51 := by
  rw [actionsOK347, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 15871, in enumeration order. -/
def actions348 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK348 : compactStabilizer (15871 : ActiveMask 5) = actions348 := by
  decide +kernel

theorem maskCount348 : (compactKeysOfMask (15871 : ActiveMask 5)
    (compactStabilizer (15871 : ActiveMask 5))).length = 35 := by
  rw [actionsOK348, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 16316, in enumeration order. -/
def actions349 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2,
    3, 5, 4, 6]⟩,
  ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4,
    6]⟩, ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2,
    4, 5, 3, 6]⟩
]

theorem actionsOK349 : compactStabilizer (16316 : ActiveMask 5) = actions349 := by
  decide +kernel

theorem maskCount349 : (compactKeysOfMask (16316 : ActiveMask 5)
    (compactStabilizer (16316 : ActiveMask 5))).length = 13 := by
  rw [actionsOK349, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 16317, in enumeration order. -/
def actions350 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2,
    3, 5, 4, 6]⟩,
  ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4,
    6]⟩, ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2,
    4, 5, 3, 6]⟩
]

theorem actionsOK350 : compactStabilizer (16317 : ActiveMask 5) = actions350 := by
  decide +kernel

theorem maskCount350 : (compactKeysOfMask (16317 : ActiveMask 5)
    (compactStabilizer (16317 : ActiveMask 5))).length = 17 := by
  rw [actionsOK350, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 16318, in enumeration order. -/
def actions351 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
]

theorem actionsOK351 : compactStabilizer (16318 : ActiveMask 5) = actions351 := by
  decide +kernel

theorem maskCount351 : (compactKeysOfMask (16318 : ActiveMask 5)
    (compactStabilizer (16318 : ActiveMask 5))).length = 27 := by
  rw [actionsOK351, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 43 of the active mask enumeration, in canonical order. -/
def maskPart43 : List (ActiveMask 5) := [15807, 15863, 15868, 15869, 15871, 16316, 16317, 16318]
/-- Part 43 of the canonical pattern counts, in the corresponding mask order. -/
def countPart43 : List Nat := [29, 17, 25, 51, 35, 13, 17, 27]

theorem partCheck43 : maskPart43.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart43 := by
  simp only [maskPart43, countPart43, List.map_cons, List.map_nil, maskCount344, maskCount345,
    maskCount346, maskCount347, maskCount348, maskCount349, maskCount350, maskCount351]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part044 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 16319, in enumeration order. -/
def actions352 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
]

theorem actionsOK352 : compactStabilizer (16319 : ActiveMask 5) = actions352 := by
  decide +kernel

theorem maskCount352 : (compactKeysOfMask (16319 : ActiveMask 5)
    (compactStabilizer (16319 : ActiveMask 5))).length = 34 := by
  rw [actionsOK352, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 16382, in enumeration order. -/
def actions353 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2,
    3, 5, 4, 6]⟩,
  ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4,
    6]⟩, ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2,
    4, 5, 3, 6]⟩
]

theorem actionsOK353 : compactStabilizer (16382 : ActiveMask 5) = actions353 := by
  decide +kernel

theorem maskCount353 : (compactKeysOfMask (16382 : ActiveMask 5)
    (compactStabilizer (16382 : ActiveMask 5))).length = 20 := by
  rw [actionsOK353, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 16383, in enumeration order. -/
def actions354 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2,
    5, 3, 4, 6]⟩,
  ⟨#[0, 1, 2, 5, 4, 3, 6], #[0, 1, 2, 5, 4, 3, 6]⟩, ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2,
    3, 5, 4, 6]⟩,
  ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4,
    6]⟩, ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2,
    4, 5, 3, 6]⟩
]

theorem actionsOK354 : compactStabilizer (16383 : ActiveMask 5) = actions354 := by
  decide +kernel

theorem maskCount354 : (compactKeysOfMask (16383 : ActiveMask 5)
    (compactStabilizer (16383 : ActiveMask 5))).length = 25 := by
  rw [actionsOK354, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 32700, in enumeration order. -/
def actions355 : List CompactAction := [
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
    4, 5, 6, 3]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2,
    3, 6, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩, ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4,
    5]⟩, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩, ⟨#[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2,
    5, 3, 6, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3,
    5]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2,
    4, 6, 3, 5]⟩,
  ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩, ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3,
    4]⟩, ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩, ⟨#[1, 0, 2, 6, 4, 3, 5], #[1, 0, 2,
    5, 4, 6, 3]⟩,
  ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩, ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2, 5, 6, 4,
    3]⟩, ⟨#[1, 0, 2, 6, 3, 5, 4], #[1, 0, 2, 4, 6, 5, 3]⟩, ⟨#[1, 0, 2, 6, 3, 4, 5], #[1, 0, 2,
    4, 5, 6, 3]⟩,
  ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩, ⟨#[1, 2, 0, 3, 4, 6, 5], #[2, 0, 1, 3, 4, 6,
    5]⟩, ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩, ⟨#[1, 2, 0, 3, 5, 6, 4], #[2, 0, 1,
    3, 6, 4, 5]⟩,
  ⟨#[1, 2, 0, 3, 6, 5, 4], #[2, 0, 1, 3, 6, 5, 4]⟩, ⟨#[1, 2, 0, 3, 6, 4, 5], #[2, 0, 1, 3, 5, 6,
    4]⟩, ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩, ⟨#[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1,
    4, 3, 6, 5]⟩,
  ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩, ⟨#[1, 2, 0, 4, 5, 6, 3], #[2, 0, 1, 6, 3, 4,
    5]⟩, ⟨#[1, 2, 0, 4, 6, 5, 3], #[2, 0, 1, 6, 3, 5, 4]⟩, ⟨#[1, 2, 0, 4, 6, 3, 5], #[2, 0, 1,
    5, 3, 6, 4]⟩,
  ⟨#[1, 2, 0, 5, 4, 3, 6], #[2, 0, 1, 5, 4, 3, 6]⟩, ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3,
    5]⟩, ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩, ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1,
    4, 6, 3, 5]⟩,
  ⟨#[1, 2, 0, 5, 6, 3, 4], #[2, 0, 1, 5, 6, 3, 4]⟩, ⟨#[1, 2, 0, 5, 6, 4, 3], #[2, 0, 1, 6, 5, 3,
    4]⟩, ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩, ⟨#[1, 2, 0, 6, 4, 3, 5], #[2, 0, 1,
    5, 4, 6, 3]⟩,
  ⟨#[1, 2, 0, 6, 5, 4, 3], #[2, 0, 1, 6, 5, 4, 3]⟩, ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4,
    3]⟩, ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩, ⟨#[1, 2, 0, 6, 3, 4, 5], #[2, 0, 1,
    4, 5, 6, 3]⟩,
  ⟨#[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 5, 6]⟩, ⟨#[2, 1, 0, 3, 4, 6, 5], #[2, 1, 0, 3, 4, 6,
    5]⟩, ⟨#[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3, 5, 4, 6]⟩, ⟨#[2, 1, 0, 3, 5, 6, 4], #[2, 1, 0,
    3, 6, 4, 5]⟩,
  ⟨#[2, 1, 0, 3, 6, 5, 4], #[2, 1, 0, 3, 6, 5, 4]⟩, ⟨#[2, 1, 0, 3, 6, 4, 5], #[2, 1, 0, 3, 5, 6,
    4]⟩, ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩, ⟨#[2, 1, 0, 4, 3, 6, 5], #[2, 1, 0,
    4, 3, 6, 5]⟩,
  ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩, ⟨#[2, 1, 0, 4, 5, 6, 3], #[2, 1, 0, 6, 3, 4,
    5]⟩, ⟨#[2, 1, 0, 4, 6, 5, 3], #[2, 1, 0, 6, 3, 5, 4]⟩, ⟨#[2, 1, 0, 4, 6, 3, 5], #[2, 1, 0,
    5, 3, 6, 4]⟩,
  ⟨#[2, 1, 0, 5, 4, 3, 6], #[2, 1, 0, 5, 4, 3, 6]⟩, ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3,
    5]⟩, ⟨#[2, 1, 0, 5, 3, 4, 6], #[2, 1, 0, 4, 5, 3, 6]⟩, ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0,
    4, 6, 3, 5]⟩,
  ⟨#[2, 1, 0, 5, 6, 3, 4], #[2, 1, 0, 5, 6, 3, 4]⟩, ⟨#[2, 1, 0, 5, 6, 4, 3], #[2, 1, 0, 6, 5, 3,
    4]⟩, ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩, ⟨#[2, 1, 0, 6, 4, 3, 5], #[2, 1, 0,
    5, 4, 6, 3]⟩,
  ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩, ⟨#[2, 1, 0, 6, 5, 3, 4], #[2, 1, 0, 5, 6, 4,
    3]⟩, ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩, ⟨#[2, 1, 0, 6, 3, 4, 5], #[2, 1, 0,
    4, 5, 6, 3]⟩,
  ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩, ⟨#[2, 0, 1, 3, 4, 6, 5], #[1, 2, 0, 3, 4, 6,
    5]⟩, ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩, ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0,
    3, 6, 4, 5]⟩,
  ⟨#[2, 0, 1, 3, 6, 5, 4], #[1, 2, 0, 3, 6, 5, 4]⟩, ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6,
    4]⟩, ⟨#[2, 0, 1, 4, 3, 5, 6], #[1, 2, 0, 4, 3, 5, 6]⟩, ⟨#[2, 0, 1, 4, 3, 6, 5], #[1, 2, 0,
    4, 3, 6, 5]⟩,
  ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩, ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4,
    5]⟩, ⟨#[2, 0, 1, 4, 6, 5, 3], #[1, 2, 0, 6, 3, 5, 4]⟩, ⟨#[2, 0, 1, 4, 6, 3, 5], #[1, 2, 0,
    5, 3, 6, 4]⟩,
  ⟨#[2, 0, 1, 5, 4, 3, 6], #[1, 2, 0, 5, 4, 3, 6]⟩, ⟨#[2, 0, 1, 5, 4, 6, 3], #[1, 2, 0, 6, 4, 3,
    5]⟩, ⟨#[2, 0, 1, 5, 3, 4, 6], #[1, 2, 0, 4, 5, 3, 6]⟩, ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0,
    4, 6, 3, 5]⟩,
  ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩, ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3,
    4]⟩, ⟨#[2, 0, 1, 6, 4, 5, 3], #[1, 2, 0, 6, 4, 5, 3]⟩, ⟨#[2, 0, 1, 6, 4, 3, 5], #[1, 2, 0,
    5, 4, 6, 3]⟩,
  ⟨#[2, 0, 1, 6, 5, 4, 3], #[1, 2, 0, 6, 5, 4, 3]⟩, ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4,
    3]⟩, ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩, ⟨#[2, 0, 1, 6, 3, 4, 5], #[1, 2, 0,
    4, 5, 6, 3]⟩
]

theorem actionsOK355 : compactStabilizer (32700 : ActiveMask 5) = actions355 := by
  decide +kernel

theorem maskCount355 : (compactKeysOfMask (32700 : ActiveMask 5)
    (compactStabilizer (32700 : ActiveMask 5))).length = 4 := by
  rw [actionsOK355, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 32701, in enumeration order. -/
def actions356 : List CompactAction := [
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
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2,
    3, 6, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩, ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4,
    5]⟩, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩, ⟨#[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2,
    5, 3, 6, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3,
    5]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2,
    4, 6, 3, 5]⟩,
  ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩, ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3,
    4]⟩, ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩, ⟨#[1, 0, 2, 6, 4, 3, 5], #[1, 0, 2,
    5, 4, 6, 3]⟩,
  ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩, ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2, 5, 6, 4,
    3]⟩, ⟨#[1, 0, 2, 6, 3, 5, 4], #[1, 0, 2, 4, 6, 5, 3]⟩, ⟨#[1, 0, 2, 6, 3, 4, 5], #[1, 0, 2,
    4, 5, 6, 3]⟩
]

theorem actionsOK356 : compactStabilizer (32701 : ActiveMask 5) = actions356 := by
  decide +kernel

theorem maskCount356 : (compactKeysOfMask (32701 : ActiveMask 5)
    (compactStabilizer (32701 : ActiveMask 5))).length = 11 := by
  rw [actionsOK356, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 32703, in enumeration order. -/
def actions357 : List CompactAction := [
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

theorem actionsOK357 : compactStabilizer (32703 : ActiveMask 5) = actions357 := by
  decide +kernel

theorem maskCount357 : (compactKeysOfMask (32703 : ActiveMask 5)
    (compactStabilizer (32703 : ActiveMask 5))).length = 13 := by
  rw [actionsOK357, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 32767, in enumeration order. -/
def actions358 : List CompactAction := [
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
    4, 5, 6, 3]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2,
    3, 6, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩, ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4,
    5]⟩, ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩, ⟨#[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2,
    5, 3, 6, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3, 6], #[1, 0, 2, 5, 4, 3, 6]⟩, ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3,
    5]⟩, ⟨#[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 4, 5, 3, 6]⟩, ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2,
    4, 6, 3, 5]⟩,
  ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩, ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3,
    4]⟩, ⟨#[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 4, 5, 3]⟩, ⟨#[1, 0, 2, 6, 4, 3, 5], #[1, 0, 2,
    5, 4, 6, 3]⟩,
  ⟨#[1, 0, 2, 6, 5, 4, 3], #[1, 0, 2, 6, 5, 4, 3]⟩, ⟨#[1, 0, 2, 6, 5, 3, 4], #[1, 0, 2, 5, 6, 4,
    3]⟩, ⟨#[1, 0, 2, 6, 3, 5, 4], #[1, 0, 2, 4, 6, 5, 3]⟩, ⟨#[1, 0, 2, 6, 3, 4, 5], #[1, 0, 2,
    4, 5, 6, 3]⟩,
  ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩, ⟨#[1, 2, 0, 3, 4, 6, 5], #[2, 0, 1, 3, 4, 6,
    5]⟩, ⟨#[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 4, 6]⟩, ⟨#[1, 2, 0, 3, 5, 6, 4], #[2, 0, 1,
    3, 6, 4, 5]⟩,
  ⟨#[1, 2, 0, 3, 6, 5, 4], #[2, 0, 1, 3, 6, 5, 4]⟩, ⟨#[1, 2, 0, 3, 6, 4, 5], #[2, 0, 1, 3, 5, 6,
    4]⟩, ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩, ⟨#[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1,
    4, 3, 6, 5]⟩,
  ⟨#[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6]⟩, ⟨#[1, 2, 0, 4, 5, 6, 3], #[2, 0, 1, 6, 3, 4,
    5]⟩, ⟨#[1, 2, 0, 4, 6, 5, 3], #[2, 0, 1, 6, 3, 5, 4]⟩, ⟨#[1, 2, 0, 4, 6, 3, 5], #[2, 0, 1,
    5, 3, 6, 4]⟩,
  ⟨#[1, 2, 0, 5, 4, 3, 6], #[2, 0, 1, 5, 4, 3, 6]⟩, ⟨#[1, 2, 0, 5, 4, 6, 3], #[2, 0, 1, 6, 4, 3,
    5]⟩, ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩, ⟨#[1, 2, 0, 5, 3, 6, 4], #[2, 0, 1,
    4, 6, 3, 5]⟩,
  ⟨#[1, 2, 0, 5, 6, 3, 4], #[2, 0, 1, 5, 6, 3, 4]⟩, ⟨#[1, 2, 0, 5, 6, 4, 3], #[2, 0, 1, 6, 5, 3,
    4]⟩, ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩, ⟨#[1, 2, 0, 6, 4, 3, 5], #[2, 0, 1,
    5, 4, 6, 3]⟩,
  ⟨#[1, 2, 0, 6, 5, 4, 3], #[2, 0, 1, 6, 5, 4, 3]⟩, ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4,
    3]⟩, ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩, ⟨#[1, 2, 0, 6, 3, 4, 5], #[2, 0, 1,
    4, 5, 6, 3]⟩,
  ⟨#[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 5, 6]⟩, ⟨#[2, 1, 0, 3, 4, 6, 5], #[2, 1, 0, 3, 4, 6,
    5]⟩, ⟨#[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3, 5, 4, 6]⟩, ⟨#[2, 1, 0, 3, 5, 6, 4], #[2, 1, 0,
    3, 6, 4, 5]⟩,
  ⟨#[2, 1, 0, 3, 6, 5, 4], #[2, 1, 0, 3, 6, 5, 4]⟩, ⟨#[2, 1, 0, 3, 6, 4, 5], #[2, 1, 0, 3, 5, 6,
    4]⟩, ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩, ⟨#[2, 1, 0, 4, 3, 6, 5], #[2, 1, 0,
    4, 3, 6, 5]⟩,
  ⟨#[2, 1, 0, 4, 5, 3, 6], #[2, 1, 0, 5, 3, 4, 6]⟩, ⟨#[2, 1, 0, 4, 5, 6, 3], #[2, 1, 0, 6, 3, 4,
    5]⟩, ⟨#[2, 1, 0, 4, 6, 5, 3], #[2, 1, 0, 6, 3, 5, 4]⟩, ⟨#[2, 1, 0, 4, 6, 3, 5], #[2, 1, 0,
    5, 3, 6, 4]⟩,
  ⟨#[2, 1, 0, 5, 4, 3, 6], #[2, 1, 0, 5, 4, 3, 6]⟩, ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3,
    5]⟩, ⟨#[2, 1, 0, 5, 3, 4, 6], #[2, 1, 0, 4, 5, 3, 6]⟩, ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0,
    4, 6, 3, 5]⟩,
  ⟨#[2, 1, 0, 5, 6, 3, 4], #[2, 1, 0, 5, 6, 3, 4]⟩, ⟨#[2, 1, 0, 5, 6, 4, 3], #[2, 1, 0, 6, 5, 3,
    4]⟩, ⟨#[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 4, 5, 3]⟩, ⟨#[2, 1, 0, 6, 4, 3, 5], #[2, 1, 0,
    5, 4, 6, 3]⟩,
  ⟨#[2, 1, 0, 6, 5, 4, 3], #[2, 1, 0, 6, 5, 4, 3]⟩, ⟨#[2, 1, 0, 6, 5, 3, 4], #[2, 1, 0, 5, 6, 4,
    3]⟩, ⟨#[2, 1, 0, 6, 3, 5, 4], #[2, 1, 0, 4, 6, 5, 3]⟩, ⟨#[2, 1, 0, 6, 3, 4, 5], #[2, 1, 0,
    4, 5, 6, 3]⟩,
  ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩, ⟨#[2, 0, 1, 3, 4, 6, 5], #[1, 2, 0, 3, 4, 6,
    5]⟩, ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩, ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0,
    3, 6, 4, 5]⟩,
  ⟨#[2, 0, 1, 3, 6, 5, 4], #[1, 2, 0, 3, 6, 5, 4]⟩, ⟨#[2, 0, 1, 3, 6, 4, 5], #[1, 2, 0, 3, 5, 6,
    4]⟩, ⟨#[2, 0, 1, 4, 3, 5, 6], #[1, 2, 0, 4, 3, 5, 6]⟩, ⟨#[2, 0, 1, 4, 3, 6, 5], #[1, 2, 0,
    4, 3, 6, 5]⟩,
  ⟨#[2, 0, 1, 4, 5, 3, 6], #[1, 2, 0, 5, 3, 4, 6]⟩, ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4,
    5]⟩, ⟨#[2, 0, 1, 4, 6, 5, 3], #[1, 2, 0, 6, 3, 5, 4]⟩, ⟨#[2, 0, 1, 4, 6, 3, 5], #[1, 2, 0,
    5, 3, 6, 4]⟩,
  ⟨#[2, 0, 1, 5, 4, 3, 6], #[1, 2, 0, 5, 4, 3, 6]⟩, ⟨#[2, 0, 1, 5, 4, 6, 3], #[1, 2, 0, 6, 4, 3,
    5]⟩, ⟨#[2, 0, 1, 5, 3, 4, 6], #[1, 2, 0, 4, 5, 3, 6]⟩, ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0,
    4, 6, 3, 5]⟩,
  ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩, ⟨#[2, 0, 1, 5, 6, 4, 3], #[1, 2, 0, 6, 5, 3,
    4]⟩, ⟨#[2, 0, 1, 6, 4, 5, 3], #[1, 2, 0, 6, 4, 5, 3]⟩, ⟨#[2, 0, 1, 6, 4, 3, 5], #[1, 2, 0,
    5, 4, 6, 3]⟩,
  ⟨#[2, 0, 1, 6, 5, 4, 3], #[1, 2, 0, 6, 5, 4, 3]⟩, ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4,
    3]⟩, ⟨#[2, 0, 1, 6, 3, 5, 4], #[1, 2, 0, 4, 6, 5, 3]⟩, ⟨#[2, 0, 1, 6, 3, 4, 5], #[1, 2, 0,
    4, 5, 6, 3]⟩
]

theorem actionsOK358 : compactStabilizer (32767 : ActiveMask 5) = actions358 := by
  decide +kernel

theorem maskCount358 : (compactKeysOfMask (32767 : ActiveMask 5)
    (compactStabilizer (32767 : ActiveMask 5))).length = 8 := by
  rw [actionsOK358, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount359 : (compactKeysOfMask (39375 : ActiveMask 5)
    (compactStabilizer (39375 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 44 of the active mask enumeration, in canonical order. -/
def maskPart44 : List (ActiveMask 5) := [16319, 16382, 16383, 32700, 32701, 32703, 32767, 39375]
/-- Part 44 of the canonical pattern counts, in the corresponding mask order. -/
def countPart44 : List Nat := [34, 20, 25, 4, 11, 13, 8, 0]

theorem partCheck44 : maskPart44.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart44 := by
  simp only [maskPart44, countPart44, List.map_cons, List.map_nil, maskCount352, maskCount353,
    maskCount354, maskCount355, maskCount356, maskCount357, maskCount358, maskCount359]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part045 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount360 : (compactKeysOfMask (39376 : ActiveMask 5)
    (compactStabilizer (39376 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount361 : (compactKeysOfMask (39377 : ActiveMask 5)
    (compactStabilizer (39377 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount362 : (compactKeysOfMask (39379 : ActiveMask 5)
    (compactStabilizer (39379 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount363 : (compactKeysOfMask (39383 : ActiveMask 5)
    (compactStabilizer (39383 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount364 : (compactKeysOfMask (39391 : ActiveMask 5)
    (compactStabilizer (39391 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount365 : (compactKeysOfMask (39408 : ActiveMask 5)
    (compactStabilizer (39408 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39409, in enumeration order. -/
def actions366 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK366 : compactStabilizer (39409 : ActiveMask 5) = actions366 := by
  decide +kernel

theorem maskCount366 : (compactKeysOfMask (39409 : ActiveMask 5)
    (compactStabilizer (39409 : ActiveMask 5))).length = 14 := by
  rw [actionsOK366, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39411, in enumeration order. -/
def actions367 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK367 : compactStabilizer (39411 : ActiveMask 5) = actions367 := by
  decide +kernel

theorem maskCount367 : (compactKeysOfMask (39411 : ActiveMask 5)
    (compactStabilizer (39411 : ActiveMask 5))).length = 21 := by
  rw [actionsOK367, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 45 of the active mask enumeration, in canonical order. -/
def maskPart45 : List (ActiveMask 5) := [39376, 39377, 39379, 39383, 39391, 39408, 39409, 39411]
/-- Part 45 of the canonical pattern counts, in the corresponding mask order. -/
def countPart45 : List Nat := [0, 0, 0, 0, 0, 0, 14, 21]

theorem partCheck45 : maskPart45.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart45 := by
  simp only [maskPart45, countPart45, List.map_cons, List.map_nil, maskCount360, maskCount361,
    maskCount362, maskCount363, maskCount364, maskCount365, maskCount366, maskCount367]

end EN.Certificate.ReplayCompact.Counts7
end
