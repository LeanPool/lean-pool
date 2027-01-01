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

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 5873, in enumeration order. -/
def actions120 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
]

theorem actionsOK120 : compactStabilizer (5873 : ActiveMask 4) = actions120 := by
  decide +kernel

theorem maskCount120 : (compactKeysOfMask (5873 : ActiveMask 4)
    (compactStabilizer (5873 : ActiveMask 4))).length = 76 := by
  rw [actionsOK120, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5875, in enumeration order. -/
def actions121 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK121 : compactStabilizer (5875 : ActiveMask 4) = actions121 := by
  decide +kernel

theorem maskCount121 : (compactKeysOfMask (5875 : ActiveMask 4)
    (compactStabilizer (5875 : ActiveMask 4))).length = 118 := by
  rw [actionsOK121, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5879, in enumeration order. -/
def actions122 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩,
  ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
]

theorem actionsOK122 : compactStabilizer (5879 : ActiveMask 4) = actions122 := by
  decide +kernel

theorem maskCount122 : (compactKeysOfMask (5879 : ActiveMask 4)
    (compactStabilizer (5879 : ActiveMask 4))).length = 98 := by
  rw [actionsOK122, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5887, in enumeration order. -/
def actions123 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩,
  ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩,
  ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩,
  ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩,
  ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩,
  ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩,
  ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩,
  ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩,
  ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩,
  ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩,
  ⟨#[0, 3, 4, 2, 1, 5], #[0, 4, 3, 1, 2, 5]⟩,
  ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩,
  ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩,
  ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩,
  ⟨#[0, 4, 3, 1, 2, 5], #[0, 3, 4, 2, 1, 5]⟩,
  ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩,
  ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
]

theorem actionsOK123 : compactStabilizer (5887 : ActiveMask 4) = actions123 := by
  decide +kernel

theorem maskCount123 : (compactKeysOfMask (5887 : ActiveMask 4)
    (compactStabilizer (5887 : ActiveMask 4))).length = 51 := by
  rw [actionsOK123, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount124 : (compactKeysOfMask (5905 : ActiveMask 4)
    (compactStabilizer (5905 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 5907, in enumeration order. -/
def actions125 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩,
  ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩,
  ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩,
  ⟨#[2, 3, 0, 5, 1, 4], #[2, 4, 0, 1, 5, 3]⟩,
  ⟨#[2, 4, 0, 1, 5, 3], #[2, 3, 0, 5, 1, 4]⟩,
  ⟨#[2, 4, 0, 5, 1, 3], #[2, 4, 0, 5, 1, 3]⟩
]

theorem actionsOK125 : compactStabilizer (5907 : ActiveMask 4) = actions125 := by
  decide +kernel

theorem maskCount125 : (compactKeysOfMask (5907 : ActiveMask 4)
    (compactStabilizer (5907 : ActiveMask 4))).length = 49 := by
  rw [actionsOK125, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5911, in enumeration order. -/
def actions126 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩,
  ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩
]

theorem actionsOK126 : compactStabilizer (5911 : ActiveMask 4) = actions126 := by
  decide +kernel

theorem maskCount126 : (compactKeysOfMask (5911 : ActiveMask 4)
    (compactStabilizer (5911 : ActiveMask 4))).length = 110 := by
  rw [actionsOK126, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5919, in enumeration order. -/
def actions127 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩,
  ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩,
  ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩,
  ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩,
  ⟨#[0, 5, 3, 2, 4, 1], #[0, 5, 3, 2, 4, 1]⟩,
  ⟨#[0, 5, 3, 4, 2, 1], #[0, 5, 4, 2, 3, 1]⟩,
  ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩,
  ⟨#[0, 5, 4, 2, 3, 1], #[0, 5, 3, 4, 2, 1]⟩
]

theorem actionsOK127 : compactStabilizer (5919 : ActiveMask 4) = actions127 := by
  decide +kernel

theorem maskCount127 : (compactKeysOfMask (5919 : ActiveMask 4)
    (compactStabilizer (5919 : ActiveMask 4))).length = 71 := by
  rw [actionsOK127, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 15 of the active mask enumeration, in canonical order. -/
def maskPart15 : List (ActiveMask 4) := [5873, 5875, 5879, 5887, 5905, 5907, 5911, 5919]
/-- Part 15 of the canonical pattern counts, in the corresponding mask order. -/
def countPart15 : List Nat := [76, 118, 98, 51, 0, 49, 110, 71]

theorem partCheck15 : maskPart15.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart15 := by
  simp only [maskPart15, countPart15, List.map_cons, List.map_nil, maskCount120,
    maskCount121, maskCount122, maskCount123, maskCount124, maskCount125,
    maskCount126, maskCount127]


end EN.Certificate.ReplayCompact.Counts6

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 5941, in enumeration order. -/
def actions128 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩,
  ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩
]

theorem actionsOK128 : compactStabilizer (5941 : ActiveMask 4) = actions128 := by
  decide +kernel

theorem maskCount128 : (compactKeysOfMask (5941 : ActiveMask 4)
    (compactStabilizer (5941 : ActiveMask 4))).length = 70 := by
  rw [actionsOK128, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5943, in enumeration order. -/
def actions129 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩
]

theorem actionsOK129 : compactStabilizer (5943 : ActiveMask 4) = actions129 := by
  decide +kernel

theorem maskCount129 : (compactKeysOfMask (5943 : ActiveMask 4)
    (compactStabilizer (5943 : ActiveMask 4))).length = 160 := by
  rw [actionsOK129, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5948, in enumeration order. -/
def actions130 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[2, 5, 0, 3, 4, 1], #[2, 5, 0, 3, 4, 1]⟩,
  ⟨#[2, 5, 0, 4, 3, 1], #[2, 5, 0, 4, 3, 1]⟩
]

theorem actionsOK130 : compactStabilizer (5948 : ActiveMask 4) = actions130 := by
  decide +kernel

theorem maskCount130 : (compactKeysOfMask (5948 : ActiveMask 4)
    (compactStabilizer (5948 : ActiveMask 4))).length = 84 := by
  rw [actionsOK130, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5949, in enumeration order. -/
def actions131 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
]

theorem actionsOK131 : compactStabilizer (5949 : ActiveMask 4) = actions131 := by
  decide +kernel

theorem maskCount131 : (compactKeysOfMask (5949 : ActiveMask 4)
    (compactStabilizer (5949 : ActiveMask 4))).length = 200 := by
  rw [actionsOK131, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5950, in enumeration order. -/
def actions132 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[2, 5, 0, 3, 4, 1], #[2, 5, 0, 3, 4, 1]⟩,
  ⟨#[2, 5, 0, 4, 3, 1], #[2, 5, 0, 4, 3, 1]⟩
]

theorem actionsOK132 : compactStabilizer (5950 : ActiveMask 4) = actions132 := by
  decide +kernel

theorem maskCount132 : (compactKeysOfMask (5950 : ActiveMask 4)
    (compactStabilizer (5950 : ActiveMask 4))).length = 109 := by
  rw [actionsOK132, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 5951, in enumeration order. -/
def actions133 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
]

theorem actionsOK133 : compactStabilizer (5951 : ActiveMask 4) = actions133 := by
  decide +kernel

theorem maskCount133 : (compactKeysOfMask (5951 : ActiveMask 4)
    (compactStabilizer (5951 : ActiveMask 4))).length = 250 := by
  rw [actionsOK133, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6007, in enumeration order. -/
def actions134 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩,
  ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩,
  ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩,
  ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩
]

theorem actionsOK134 : compactStabilizer (6007 : ActiveMask 4) = actions134 := by
  decide +kernel

theorem maskCount134 : (compactKeysOfMask (6007 : ActiveMask 4)
    (compactStabilizer (6007 : ActiveMask 4))).length = 69 := by
  rw [actionsOK134, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 6010, in enumeration order. -/
def actions135 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
]

theorem actionsOK135 : compactStabilizer (6010 : ActiveMask 4) = actions135 := by
  decide +kernel

theorem maskCount135 : (compactKeysOfMask (6010 : ActiveMask 4)
    (compactStabilizer (6010 : ActiveMask 4))).length = 165 := by
  rw [actionsOK135, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 16 of the active mask enumeration, in canonical order. -/
def maskPart16 : List (ActiveMask 4) := [5941, 5943, 5948, 5949, 5950, 5951, 6007, 6010]
/-- Part 16 of the canonical pattern counts, in the corresponding mask order. -/
def countPart16 : List Nat := [70, 160, 84, 200, 109, 250, 69, 165]

theorem partCheck16 : maskPart16.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart16 := by
  simp only [maskPart16, countPart16, List.map_cons, List.map_nil, maskCount128,
    maskCount129, maskCount130, maskCount131, maskCount132, maskCount133,
    maskCount134, maskCount135]


end EN.Certificate.ReplayCompact.Counts6
