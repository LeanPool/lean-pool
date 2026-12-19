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

/-- Branch 0 of the automorphisms for catalogue entry 114. -/
def actions114Branch0 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩,
  ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩,
  ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩,
  ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩,
  ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩,
  ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩,
  ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩,
  ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩,
  ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩,
  ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
]

theorem actions114Branch0_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) 1 [1, 2, 3, 4, 5] =
      actions114Branch0 := by
  decide +kernel

/-- Branch 1 of the automorphisms for catalogue entry 114. -/
def actions114Branch1 : List CompactAction := [
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩,
  ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩,
  ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩,
  ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩,
  ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩,
  ⟨#[1, 2, 0, 3, 5, 4], #[2, 0, 1, 3, 5, 4]⟩,
  ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩,
  ⟨#[1, 2, 0, 4, 5, 3], #[2, 0, 1, 5, 3, 4]⟩,
  ⟨#[1, 2, 0, 5, 4, 3], #[2, 0, 1, 5, 4, 3]⟩,
  ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
]

theorem actions114Branch1_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) (Equiv.swap 0 1) [1, 2, 3, 4, 5] =
      actions114Branch1 := by
  decide +kernel

/-- Branch 2 of the automorphisms for catalogue entry 114. -/
def actions114Branch2 : List CompactAction := [
  ⟨#[2, 1, 0, 3, 4, 5], #[2, 1, 0, 3, 4, 5]⟩,
  ⟨#[2, 1, 0, 3, 5, 4], #[2, 1, 0, 3, 5, 4]⟩,
  ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩,
  ⟨#[2, 1, 0, 4, 5, 3], #[2, 1, 0, 5, 3, 4]⟩,
  ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩,
  ⟨#[2, 1, 0, 5, 3, 4], #[2, 1, 0, 4, 5, 3]⟩,
  ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩,
  ⟨#[2, 0, 1, 3, 5, 4], #[1, 2, 0, 3, 5, 4]⟩,
  ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩,
  ⟨#[2, 0, 1, 4, 5, 3], #[1, 2, 0, 5, 3, 4]⟩,
  ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩,
  ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
]

theorem actions114Branch2_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) (Equiv.swap 0 2) [1, 2, 3, 4, 5] =
      actions114Branch2 := by
  decide +kernel

/-- Branch 3 of the automorphisms for catalogue entry 114. -/
def actions114Branch3 : List CompactAction := [
  ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 0, 2, 1], #[3, 5, 4, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 1, 0, 2], #[4, 3, 5, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 1, 2, 0], #[5, 3, 4, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 2, 1, 0], #[5, 4, 3, 0, 1, 2]⟩,
  ⟨#[3, 4, 5, 2, 0, 1], #[4, 5, 3, 0, 1, 2]⟩,
  ⟨#[3, 5, 4, 0, 2, 1], #[3, 5, 4, 0, 2, 1]⟩,
  ⟨#[3, 5, 4, 0, 1, 2], #[3, 4, 5, 0, 2, 1]⟩,
  ⟨#[3, 5, 4, 2, 0, 1], #[4, 5, 3, 0, 2, 1]⟩,
  ⟨#[3, 5, 4, 2, 1, 0], #[5, 4, 3, 0, 2, 1]⟩,
  ⟨#[3, 5, 4, 1, 2, 0], #[5, 3, 4, 0, 2, 1]⟩,
  ⟨#[3, 5, 4, 1, 0, 2], #[4, 3, 5, 0, 2, 1]⟩
]

theorem actions114Branch3_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) (Equiv.swap 0 3) [1, 2, 3, 4, 5] =
      actions114Branch3 := by
  decide +kernel

/-- Branch 4 of the automorphisms for catalogue entry 114. -/
def actions114Branch4 : List CompactAction := [
  ⟨#[4, 3, 5, 1, 0, 2], #[4, 3, 5, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 1, 2, 0], #[5, 3, 4, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 0, 2, 1], #[3, 5, 4, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 2, 0, 1], #[4, 5, 3, 1, 0, 2]⟩,
  ⟨#[4, 3, 5, 2, 1, 0], #[5, 4, 3, 1, 0, 2]⟩,
  ⟨#[4, 5, 3, 2, 0, 1], #[4, 5, 3, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 2, 1, 0], #[5, 4, 3, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 0, 2, 1], #[3, 5, 4, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 0, 1, 2], #[3, 4, 5, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 1, 0, 2], #[4, 3, 5, 2, 0, 1]⟩,
  ⟨#[4, 5, 3, 1, 2, 0], #[5, 3, 4, 2, 0, 1]⟩
]

theorem actions114Branch4_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) (Equiv.swap 0 4) [1, 2, 3, 4, 5] =
      actions114Branch4 := by
  decide +kernel

/-- Branch 5 of the automorphisms for catalogue entry 114. -/
def actions114Branch5 : List CompactAction := [
  ⟨#[5, 3, 4, 1, 2, 0], #[5, 3, 4, 1, 2, 0]⟩,
  ⟨#[5, 3, 4, 1, 0, 2], #[4, 3, 5, 1, 2, 0]⟩,
  ⟨#[5, 3, 4, 2, 1, 0], #[5, 4, 3, 1, 2, 0]⟩,
  ⟨#[5, 3, 4, 2, 0, 1], #[4, 5, 3, 1, 2, 0]⟩,
  ⟨#[5, 3, 4, 0, 2, 1], #[3, 5, 4, 1, 2, 0]⟩,
  ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩,
  ⟨#[5, 4, 3, 2, 1, 0], #[5, 4, 3, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 2, 0, 1], #[4, 5, 3, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 1, 2, 0], #[5, 3, 4, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 1, 0, 2], #[4, 3, 5, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 0, 1, 2], #[3, 4, 5, 2, 1, 0]⟩,
  ⟨#[5, 4, 3, 0, 2, 1], #[3, 5, 4, 2, 1, 0]⟩
]

theorem actions114Branch5_eq :
    compactStabilizerBranch (4060 : ActiveMask 4) (Equiv.swap 0 5) [1, 2, 3, 4, 5] =
      actions114Branch5 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 4060, in enumeration order. -/
def actions114 : List CompactAction :=
  actions114Branch0 ++ actions114Branch1 ++ actions114Branch2 ++ actions114Branch3 ++
    actions114Branch4 ++ actions114Branch5

theorem actionsOK114 : compactStabilizer (4060 : ActiveMask 4) = actions114 := by
  rw [compactStabilizer_branches _ 0 [1, 2, 3, 4, 5] (by decide +kernel)]
  have allColours : ([1, 2, 3, 4, 5] : List (Fin 6)).filter
      (fun b => maskVertexColour (4060 : ActiveMask 4) 0 ==
        maskVertexColour (4060 : ActiveMask 4) b) =
        [1, 2, 3, 4, 5] := by
    decide +kernel
  rw [allColours]
  simp only [List.flatMap_cons, List.flatMap_nil, actions114Branch0_eq, actions114Branch1_eq,
    actions114Branch2_eq, actions114Branch3_eq, actions114Branch4_eq, actions114Branch5_eq]
  rfl

theorem maskCount114 : (compactKeysOfMask (4060 : ActiveMask 4)
    (compactStabilizer (4060 : ActiveMask 4))).length = 11 := by
  rw [actionsOK114, compactKeysOfMask_grouped]
  decide +kernel

end EN.Certificate.ReplayCompact.Counts6
