/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check the stabilizer of the six-vertex mask in first-position branches. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- The automorphisms for which active position zero maps to position 0. -/
def actions152To0 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0,
    1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩,
  ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩,
  ⟨#[0,
    1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩,
  ⟨#[0, 1, 5, 4, 2, 3], #[0, 1, 4, 5, 3, 2]⟩
]

private theorem actions152To0Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) 1 [1, 2, 3, 4, 5] =
      actions152To0 := by
  decide +kernel

/-- The automorphisms for which active position zero maps to position 1. -/
def actions152To1 : List CompactAction := [
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1,
    0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩,
  ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩,
  ⟨#[1,
    0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩,
  ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
]

private theorem actions152To1Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) (Equiv.swap 0 1) [1, 2, 3, 4, 5] =
      actions152To1 := by
  decide +kernel

/-- The automorphisms for which active position zero maps to position 2. -/
def actions152To2 : List CompactAction := [
  ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩,
  ⟨#[2, 3, 0, 1, 5, 4], #[2, 3, 0, 1, 5, 4]⟩,
  ⟨#[2,
    3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩,
  ⟨#[2, 3, 1, 0, 5, 4], #[3, 2, 0, 1, 5, 4]⟩,
  ⟨#[2, 3, 4, 5, 0, 1], #[4, 5, 0, 1, 2, 3]⟩,
  ⟨#[2, 3, 4, 5, 1, 0], #[5, 4, 0, 1, 2, 3]⟩,
  ⟨#[2,
    3, 5, 4, 1, 0], #[5, 4, 0, 1, 3, 2]⟩,
  ⟨#[2, 3, 5, 4, 0, 1], #[4, 5, 0, 1, 3, 2]⟩
]

private theorem actions152To2Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) (Equiv.swap 0 2) [1, 2, 3, 4, 5] =
      actions152To2 := by
  decide +kernel

/-- The automorphisms for which active position zero maps to position 3. -/
def actions152To3 : List CompactAction := [
  ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩,
  ⟨#[3, 2, 1, 0, 5, 4], #[3, 2, 1, 0, 5, 4]⟩,
  ⟨#[3,
    2, 0, 1, 4, 5], #[2, 3, 1, 0, 4, 5]⟩,
  ⟨#[3, 2, 0, 1, 5, 4], #[2, 3, 1, 0, 5, 4]⟩,
  ⟨#[3, 2, 4, 5, 1, 0], #[5, 4, 1, 0, 2, 3]⟩,
  ⟨#[3, 2, 4, 5, 0, 1], #[4, 5, 1, 0, 2, 3]⟩,
  ⟨#[3,
    2, 5, 4, 0, 1], #[4, 5, 1, 0, 3, 2]⟩,
  ⟨#[3, 2, 5, 4, 1, 0], #[5, 4, 1, 0, 3, 2]⟩
]

private theorem actions152To3Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) (Equiv.swap 0 3) [1, 2, 3, 4, 5] =
      actions152To3 := by
  decide +kernel

/-- The automorphisms for which active position zero maps to position 4. -/
def actions152To4 : List CompactAction := [
  ⟨#[4, 5, 2, 3, 0, 1], #[4, 5, 2, 3, 0, 1]⟩,
  ⟨#[4, 5, 2, 3, 1, 0], #[5, 4, 2, 3, 0, 1]⟩,
  ⟨#[4,
    5, 3, 2, 0, 1], #[4, 5, 3, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 2, 1, 0], #[5, 4, 3, 2, 0, 1]⟩,
  ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩,
  ⟨#[4, 5, 0, 1, 3, 2], #[2, 3, 5, 4, 0, 1]⟩,
  ⟨#[4,
    5, 1, 0, 3, 2], #[3, 2, 5, 4, 0, 1]⟩,
  ⟨#[4, 5, 1, 0, 2, 3], #[3, 2, 4, 5, 0, 1]⟩
]

private theorem actions152To4Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) (Equiv.swap 0 4) [1, 2, 3, 4, 5] =
      actions152To4 := by
  decide +kernel

/-- The automorphisms for which active position zero maps to position 5. -/
def actions152To5 : List CompactAction := [
  ⟨#[5, 4, 2, 3, 1, 0], #[5, 4, 2, 3, 1, 0]⟩,
  ⟨#[5, 4, 2, 3, 0, 1], #[4, 5, 2, 3, 1, 0]⟩,
  ⟨#[5,
    4, 3, 2, 1, 0], #[5, 4, 3, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 2, 0, 1], #[4, 5, 3, 2, 1, 0]⟩,
  ⟨#[5, 4, 1, 0, 2, 3], #[3, 2, 4, 5, 1, 0]⟩,
  ⟨#[5, 4, 1, 0, 3, 2], #[3, 2, 5, 4, 1, 0]⟩,
  ⟨#[5,
    4, 0, 1, 3, 2], #[2, 3, 5, 4, 1, 0]⟩,
  ⟨#[5, 4, 0, 1, 2, 3], #[2, 3, 4, 5, 1, 0]⟩
]

private theorem actions152To5Checked :
    compactStabilizerBranch (15870 : ActiveMask 4) (Equiv.swap 0 5) [1, 2, 3, 4, 5] =
      actions152To5 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 15870, in enumeration order. -/
def actions152 : List CompactAction :=
  actions152To0 ++ actions152To1 ++ actions152To2 ++
    actions152To3 ++ actions152To4 ++ actions152To5

theorem actionsOK152 : compactStabilizer (15870 : ActiveMask 4) = actions152 := by
  rw [compactStabilizer_branches _ 0 [1, 2, 3, 4, 5] (by decide +kernel)]
  have colours : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
      (fun b => maskVertexColour (15870 : ActiveMask 4) 0 ==
        maskVertexColour (15870 : ActiveMask 4) b) = [1, 2, 3, 4, 5] := by
    decide +kernel
  rw [colours]
  simp only [List.flatMap_cons, List.flatMap_nil, actions152To0Checked, actions152To1Checked,
    actions152To2Checked, actions152To3Checked, actions152To4Checked, actions152To5Checked]
  simp [actions152]

end EN.Certificate.ReplayCompact.Counts6
