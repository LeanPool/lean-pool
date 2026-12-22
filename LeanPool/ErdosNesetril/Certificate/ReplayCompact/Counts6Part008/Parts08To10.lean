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

theorem maskCount64 : (compactKeysOfMask (751 : ActiveMask 4)
    (compactStabilizer (751 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 758, in enumeration order. -/
def actions65 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK65 : compactStabilizer (758 : ActiveMask 4) = actions65 := by
  decide +kernel

theorem maskCount65 : (compactKeysOfMask (758 : ActiveMask 4)
    (compactStabilizer (758 : ActiveMask 4))).length = 63 := by
  rw [actionsOK65, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 759, in enumeration order. -/
def actions66 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK66 : compactStabilizer (759 : ActiveMask 4) = actions66 := by
  decide +kernel

theorem maskCount66 : (compactKeysOfMask (759 : ActiveMask 4)
    (compactStabilizer (759 : ActiveMask 4))).length = 84 := by
  rw [actionsOK66, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 760, in enumeration order. -/
def actions67 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK67 : compactStabilizer (760 : ActiveMask 4) = actions67 := by
  decide +kernel

theorem maskCount67 : (compactKeysOfMask (760 : ActiveMask 4)
    (compactStabilizer (760 : ActiveMask 4))).length = 101 := by
  rw [actionsOK67, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 761, in enumeration order. -/
def actions68 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK68 : compactStabilizer (761 : ActiveMask 4) = actions68 := by
  decide +kernel

theorem maskCount68 : (compactKeysOfMask (761 : ActiveMask 4)
    (compactStabilizer (761 : ActiveMask 4))).length = 138 := by
  rw [actionsOK68, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 762, in enumeration order. -/
def actions69 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK69 : compactStabilizer (762 : ActiveMask 4) = actions69 := by
  decide +kernel

theorem maskCount69 : (compactKeysOfMask (762 : ActiveMask 4)
    (compactStabilizer (762 : ActiveMask 4))).length = 196 := by
  rw [actionsOK69, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 763, in enumeration order. -/
def actions70 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
]

theorem actionsOK70 : compactStabilizer (763 : ActiveMask 4) = actions70 := by
  decide +kernel

theorem maskCount70 : (compactKeysOfMask (763 : ActiveMask 4)
    (compactStabilizer (763 : ActiveMask 4))).length = 252 := by
  rw [actionsOK70, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 766, in enumeration order. -/
def actions71 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK71 : compactStabilizer (766 : ActiveMask 4) = actions71 := by
  decide +kernel

theorem maskCount71 : (compactKeysOfMask (766 : ActiveMask 4)
    (compactStabilizer (766 : ActiveMask 4))).length = 156 := by
  rw [actionsOK71, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 8 of the active mask enumeration, in canonical order. -/
def maskPart8 : List (ActiveMask 4) := [751, 758, 759, 760, 761, 762, 763, 766]
/-- Part 8 of the canonical pattern counts, in the corresponding mask order. -/
def countPart8 : List Nat := [0, 63, 84, 101, 138, 196, 252, 156]

theorem partCheck8 : maskPart8.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart8 := by
  simp only [maskPart8, countPart8, List.map_cons, List.map_nil, maskCount64,
    maskCount65, maskCount66, maskCount67, maskCount68, maskCount69,
    maskCount70, maskCount71]

end EN.Certificate.ReplayCompact.Counts6

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 767, in enumeration order. -/
def actions72 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
]

theorem actionsOK72 : compactStabilizer (767 : ActiveMask 4) = actions72 := by
  decide +kernel

theorem maskCount72 : (compactKeysOfMask (767 : ActiveMask 4)
    (compactStabilizer (767 : ActiveMask 4))).length = 200 := by
  rw [actionsOK72, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount73 : (compactKeysOfMask (920 : ActiveMask 4)
    (compactStabilizer (920 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem maskCount74 : (compactKeysOfMask (921 : ActiveMask 4)
    (compactStabilizer (921 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 922, in enumeration order. -/
def actions75 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK75 : compactStabilizer (922 : ActiveMask 4) = actions75 := by
  decide +kernel

theorem maskCount75 : (compactKeysOfMask (922 : ActiveMask 4)
    (compactStabilizer (922 : ActiveMask 4))).length = 86 := by
  rw [actionsOK75, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 923, in enumeration order. -/
def actions76 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK76 : compactStabilizer (923 : ActiveMask 4) = actions76 := by
  decide +kernel

theorem maskCount76 : (compactKeysOfMask (923 : ActiveMask 4)
    (compactStabilizer (923 : ActiveMask 4))).length = 118 := by
  rw [actionsOK76, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 926, in enumeration order. -/
def actions77 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
]

theorem actionsOK77 : compactStabilizer (926 : ActiveMask 4) = actions77 := by
  decide +kernel

theorem maskCount77 : (compactKeysOfMask (926 : ActiveMask 4)
    (compactStabilizer (926 : ActiveMask 4))).length = 82 := by
  rw [actionsOK77, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 927, in enumeration order. -/
def actions78 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
]

theorem actionsOK78 : compactStabilizer (927 : ActiveMask 4) = actions78 := by
  decide +kernel

theorem maskCount78 : (compactKeysOfMask (927 : ActiveMask 4)
    (compactStabilizer (927 : ActiveMask 4))).length = 110 := by
  rw [actionsOK78, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 954, in enumeration order. -/
def actions79 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
]

theorem actionsOK79 : compactStabilizer (954 : ActiveMask 4) = actions79 := by
  decide +kernel

theorem maskCount79 : (compactKeysOfMask (954 : ActiveMask 4)
    (compactStabilizer (954 : ActiveMask 4))).length = 67 := by
  rw [actionsOK79, compactKeysOfMask_grouped]
  decide +kernel

/-- Part 9 of the active mask enumeration, in canonical order. -/
def maskPart9 : List (ActiveMask 4) := [767, 920, 921, 922, 923, 926, 927, 954]
/-- Part 9 of the canonical pattern counts, in the corresponding mask order. -/
def countPart9 : List Nat := [200, 0, 0, 86, 118, 82, 110, 67]

theorem partCheck9 : maskPart9.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart9 := by
  simp only [maskPart9, countPart9, List.map_cons, List.map_nil, maskCount72,
    maskCount73, maskCount74, maskCount75, maskCount76, maskCount77,
    maskCount78, maskCount79]

end EN.Certificate.ReplayCompact.Counts6

namespace EN.Certificate.ReplayCompact.Counts6

/-- The automorphisms of the active graph with mask 955, in enumeration order. -/
def actions80 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
]

theorem actionsOK80 : compactStabilizer (955 : ActiveMask 4) = actions80 := by
  decide +kernel

theorem maskCount80 : (compactKeysOfMask (955 : ActiveMask 4)
    (compactStabilizer (955 : ActiveMask 4))).length = 90 := by
  rw [actionsOK80, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 956, in enumeration order. -/
def actions81 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK81 : compactStabilizer (956 : ActiveMask 4) = actions81 := by
  decide +kernel

theorem maskCount81 : (compactKeysOfMask (956 : ActiveMask 4)
    (compactStabilizer (956 : ActiveMask 4))).length = 63 := by
  rw [actionsOK81, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 957, in enumeration order. -/
def actions82 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK82 : compactStabilizer (957 : ActiveMask 4) = actions82 := by
  decide +kernel

theorem maskCount82 : (compactKeysOfMask (957 : ActiveMask 4)
    (compactStabilizer (957 : ActiveMask 4))).length = 84 := by
  rw [actionsOK82, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 958, in enumeration order. -/
def actions83 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK83 : compactStabilizer (958 : ActiveMask 4) = actions83 := by
  decide +kernel

theorem maskCount83 : (compactKeysOfMask (958 : ActiveMask 4)
    (compactStabilizer (958 : ActiveMask 4))).length = 156 := by
  rw [actionsOK83, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 959, in enumeration order. -/
def actions84 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
]

theorem actionsOK84 : compactStabilizer (959 : ActiveMask 4) = actions84 := by
  decide +kernel

theorem maskCount84 : (compactKeysOfMask (959 : ActiveMask 4)
    (compactStabilizer (959 : ActiveMask 4))).length = 200 := by
  rw [actionsOK84, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1022, in enumeration order. -/
def actions85 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK85 : compactStabilizer (1022 : ActiveMask 4) = actions85 := by
  decide +kernel

theorem maskCount85 : (compactKeysOfMask (1022 : ActiveMask 4)
    (compactStabilizer (1022 : ActiveMask 4))).length = 70 := by
  rw [actionsOK85, compactKeysOfMask_grouped]
  decide +kernel

/-- The automorphisms of the active graph with mask 1023, in enumeration order. -/
def actions86 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩,
  ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩,
  ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
]

theorem actionsOK86 : compactStabilizer (1023 : ActiveMask 4) = actions86 := by
  decide +kernel

theorem maskCount86 : (compactKeysOfMask (1023 : ActiveMask 4)
    (compactStabilizer (1023 : ActiveMask 4))).length = 90 := by
  rw [actionsOK86, compactKeysOfMask_grouped]
  decide +kernel

theorem maskCount87 : (compactKeysOfMask (1743 : ActiveMask 4)
    (compactStabilizer (1743 : ActiveMask 4))).length = 0 := by
  decide +kernel

/-- Part 10 of the active mask enumeration, in canonical order. -/
def maskPart10 : List (ActiveMask 4) := [955, 956, 957, 958, 959, 1022, 1023, 1743]
/-- Part 10 of the canonical pattern counts, in the corresponding mask order. -/
def countPart10 : List Nat := [90, 63, 84, 156, 200, 70, 90, 0]

theorem partCheck10 : maskPart10.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart10 := by
  simp only [maskPart10, countPart10, List.map_cons, List.map_nil, maskCount80,
    maskCount81, maskCount82, maskCount83, maskCount84, maskCount85,
    maskCount86, maskCount87]

end EN.Certificate.ReplayCompact.Counts6
