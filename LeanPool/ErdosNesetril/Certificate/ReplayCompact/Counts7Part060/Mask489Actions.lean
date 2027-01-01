/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactBranches

/-! Verify the automorphisms of the seven-vertex graph with active mask 42047. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms in which active position one maps to position 1. -/
def actions489To1 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩,
  ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4, 2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩,
  ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩,
  ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩,
  ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
]

private theorem actions489To1_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) 1 [2, 3, 4, 5, 6] =
      actions489To1 := by
  decide +kernel

/-- The automorphisms in which active position one maps to position 2. -/
def actions489To2 : List CompactAction := [
  ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩,
  ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩,
  ⟨#[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1, 2, 5, 6, 4]⟩,
  ⟨#[0, 2, 3, 6, 1, 4, 5], #[0, 4, 1, 2, 5, 6, 3]⟩,
  ⟨#[0, 2, 4, 1, 6, 3, 5], #[0, 3, 1, 5, 2, 6, 4]⟩,
  ⟨#[0, 2, 4, 6, 1, 3, 5], #[0, 4, 1, 5, 2, 6, 3]⟩,
  ⟨#[0, 2, 6, 3, 4, 1, 5], #[0, 5, 1, 3, 4, 6, 2]⟩,
  ⟨#[0, 2, 6, 4, 3, 1, 5], #[0, 5, 1, 4, 3, 6, 2]⟩
]

private theorem actions489To2_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) (Equiv.swap 1 2) [2, 3, 4, 5, 6] =
      actions489To2 := by
  decide +kernel

/-- The automorphisms in which active position one maps to position 3. -/
def actions489To3 : List CompactAction := [
  ⟨#[0, 3, 2, 1, 6, 5, 4], #[0, 3, 2, 1, 6, 5, 4]⟩,
  ⟨#[0, 3, 2, 6, 1, 5, 4], #[0, 4, 2, 1, 6, 5, 3]⟩,
  ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩,
  ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩,
  ⟨#[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 1, 6, 2, 4]⟩,
  ⟨#[0, 3, 5, 6, 1, 2, 4], #[0, 4, 5, 1, 6, 2, 3]⟩,
  ⟨#[0, 3, 6, 5, 2, 1, 4], #[0, 5, 4, 1, 6, 3, 2]⟩,
  ⟨#[0, 3, 6, 2, 5, 1, 4], #[0, 5, 3, 1, 6, 4, 2]⟩
]

private theorem actions489To3_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) (Equiv.swap 1 3) [2, 3, 4, 5, 6] =
      actions489To3 := by
  decide +kernel

/-- The automorphisms in which active position one maps to position 4. -/
def actions489To4 : List CompactAction := [
  ⟨#[0, 4, 2, 1, 6, 5, 3], #[0, 3, 2, 6, 1, 5, 4]⟩,
  ⟨#[0, 4, 2, 6, 1, 5, 3], #[0, 4, 2, 6, 1, 5, 3]⟩,
  ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩,
  ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩,
  ⟨#[0, 4, 5, 1, 6, 2, 3], #[0, 3, 5, 6, 1, 2, 4]⟩,
  ⟨#[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5, 6, 1, 2, 3]⟩,
  ⟨#[0, 4, 6, 5, 2, 1, 3], #[0, 5, 4, 6, 1, 3, 2]⟩,
  ⟨#[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2]⟩
]

private theorem actions489To4_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) (Equiv.swap 1 4) [2, 3, 4, 5, 6] =
      actions489To4 := by
  decide +kernel

/-- The automorphisms in which active position one maps to position 5. -/
def actions489To5 : List CompactAction := [
  ⟨#[0, 5, 3, 1, 6, 4, 2], #[0, 3, 6, 2, 5, 1, 4]⟩,
  ⟨#[0, 5, 3, 6, 1, 4, 2], #[0, 4, 6, 2, 5, 1, 3]⟩,
  ⟨#[0, 5, 4, 1, 6, 3, 2], #[0, 3, 6, 5, 2, 1, 4]⟩,
  ⟨#[0, 5, 4, 6, 1, 3, 2], #[0, 4, 6, 5, 2, 1, 3]⟩,
  ⟨#[0, 5, 1, 3, 4, 6, 2], #[0, 2, 6, 3, 4, 1, 5]⟩,
  ⟨#[0, 5, 1, 4, 3, 6, 2], #[0, 2, 6, 4, 3, 1, 5]⟩,
  ⟨#[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 1, 2]⟩,
  ⟨#[0, 5, 6, 4, 3, 1, 2], #[0, 5, 6, 4, 3, 1, 2]⟩
]

private theorem actions489To5_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) (Equiv.swap 1 5) [2, 3, 4, 5, 6] =
      actions489To5 := by
  decide +kernel

/-- The automorphisms in which active position one maps to position 6. -/
def actions489To6 : List CompactAction := [
  ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩,
  ⟨#[0, 6, 2, 4, 3, 5, 1], #[0, 6, 2, 4, 3, 5, 1]⟩,
  ⟨#[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 2, 5, 4, 1]⟩,
  ⟨#[0, 6, 3, 5, 2, 4, 1], #[0, 6, 4, 2, 5, 3, 1]⟩,
  ⟨#[0, 6, 4, 2, 5, 3, 1], #[0, 6, 3, 5, 2, 4, 1]⟩,
  ⟨#[0, 6, 4, 5, 2, 3, 1], #[0, 6, 4, 5, 2, 3, 1]⟩,
  ⟨#[0, 6, 5, 3, 4, 2, 1], #[0, 6, 5, 3, 4, 2, 1]⟩,
  ⟨#[0, 6, 5, 4, 3, 2, 1], #[0, 6, 5, 4, 3, 2, 1]⟩
]

private theorem actions489To6_checked :
    compactStabilizerBranch (42047 : ActiveMask 5) (Equiv.swap 1 6) [2, 3, 4, 5, 6] =
      actions489To6 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 42047, in enumeration order. -/
def actions489 : List CompactAction :=
  actions489To1 ++ actions489To2 ++ actions489To3 ++
    actions489To4 ++ actions489To5 ++ actions489To6

theorem actionsOK489 : compactStabilizer (42047 : ActiveMask 5) = actions489 := by
  rw [compactStabilizer_branches _ 0 [1, 2, 3, 4, 5, 6] (by decide +kernel)]
  have firstColours : ([1, 2, 3, 4, 5, 6] : List (Fin 7)).filter
      (fun b => maskVertexColour (42047 : ActiveMask 5) 0 ==
        maskVertexColour (42047 : ActiveMask 5) b) = [] := by
    decide +kernel
  simp only [firstColours, List.flatMap_nil, List.append_nil]
  rw [compactStabilizerBranch_cons]
  have secondColours : ([2, 3, 4, 5, 6] : List (Fin 7)).filter
      (fun b => maskVertexColour (42047 : ActiveMask 5) 1 ==
        maskVertexColour (42047 : ActiveMask 5) b) = [2, 3, 4, 5, 6] := by
    decide +kernel
  rw [secondColours]
  simp only [List.flatMap_cons, List.flatMap_nil, one_mul, actions489To1_checked,
    actions489To2_checked, actions489To3_checked, actions489To4_checked,
    actions489To5_checked, actions489To6_checked]
  simp [actions489]

end EN.Certificate.ReplayCompact.Counts7
