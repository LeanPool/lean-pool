/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the stabilizer and compact canonical-key count for one graph mask. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- The automorphisms of the active graph with mask 7167, in enumeration order. -/
def actions148 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK148 : compactStabilizer (7167 : ActiveMask 4) = actions148 := by
  decide +kernel

theorem maskCount148 : (compactKeysOfMask (7167 : ActiveMask 4)
    (compactStabilizer (7167 : ActiveMask 4))).length = 162 := by
  rw [actionsOK148, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 8157, in enumeration order. -/
def actions149 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 1, 0, 2], #[4, 3, 5, 0, 1, 2]⟩,
  ⟨#[4, 3, 5, 1, 0, 2], #[4, 3, 5, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
]

theorem actionsOK149 : compactStabilizer (8157 : ActiveMask 4) = actions149 := by
  decide +kernel

theorem maskCount149 : (compactKeysOfMask (8157 : ActiveMask 4)
    (compactStabilizer (8157 : ActiveMask 4))).length = 87 := by
  rw [actionsOK149, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 8159, in enumeration order. -/
def actions150 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
]

theorem actionsOK150 : compactStabilizer (8159 : ActiveMask 4) = actions150 := by
  decide +kernel

theorem maskCount150 : (compactKeysOfMask (8159 : ActiveMask 4)
    (compactStabilizer (8159 : ActiveMask 4))).length = 190 := by
  rw [actionsOK150, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 8191, in enumeration order. -/
def actions151 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩,
  ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩,
  ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩,
  ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩,
  ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩,
  ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
]

theorem actionsOK151 : compactStabilizer (8191 : ActiveMask 4) = actions151 := by
  decide +kernel

theorem maskCount151 : (compactKeysOfMask (8191 : ActiveMask 4)
    (compactStabilizer (8191 : ActiveMask 4))).length = 99 := by
  rw [actionsOK151, compactKeysOfMask_grouped]
  decide +kernel


end EN.Certificate.ReplayCompact.Counts6
