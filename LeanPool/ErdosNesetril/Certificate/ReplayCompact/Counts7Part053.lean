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

/- EN.Certificate.ReplayCompact.Counts7Part053 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39663, in enumeration order. -/
def actions424 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK424 : compactStabilizer (39663 : ActiveMask 5) = actions424 := by
  decide +kernel

theorem maskCount424 : (compactKeysOfMask (39663 : ActiveMask 5)
    (compactStabilizer (39663 : ActiveMask 5))).length = 42 := by
  rw [actionsOK424, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39664, in enumeration order. -/
def actions425 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK425 : compactStabilizer (39664 : ActiveMask 5) = actions425 := by
  decide +kernel

theorem maskCount425 : (compactKeysOfMask (39664 : ActiveMask 5)
    (compactStabilizer (39664 : ActiveMask 5))).length = 24 := by
  rw [actionsOK425, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39665, in enumeration order. -/
def actions426 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK426 : compactStabilizer (39665 : ActiveMask 5) = actions426 := by
  decide +kernel

theorem maskCount426 : (compactKeysOfMask (39665 : ActiveMask 5)
    (compactStabilizer (39665 : ActiveMask 5))).length = 31 := by
  rw [actionsOK426, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39666, in enumeration order. -/
def actions427 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK427 : compactStabilizer (39666 : ActiveMask 5) = actions427 := by
  decide +kernel

theorem maskCount427 : (compactKeysOfMask (39666 : ActiveMask 5)
    (compactStabilizer (39666 : ActiveMask 5))).length = 45 := by
  rw [actionsOK427, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39667, in enumeration order. -/
def actions428 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK428 : compactStabilizer (39667 : ActiveMask 5) = actions428 := by
  decide +kernel

theorem maskCount428 : (compactKeysOfMask (39667 : ActiveMask 5)
    (compactStabilizer (39667 : ActiveMask 5))).length = 55 := by
  rw [actionsOK428, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39670, in enumeration order. -/
def actions429 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK429 : compactStabilizer (39670 : ActiveMask 5) = actions429 := by
  decide +kernel

theorem maskCount429 : (compactKeysOfMask (39670 : ActiveMask 5)
    (compactStabilizer (39670 : ActiveMask 5))).length = 34 := by
  rw [actionsOK429, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39671, in enumeration order. -/
def actions430 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK430 : compactStabilizer (39671 : ActiveMask 5) = actions430 := by
  decide +kernel

theorem maskCount430 : (compactKeysOfMask (39671 : ActiveMask 5)
    (compactStabilizer (39671 : ActiveMask 5))).length = 42 := by
  rw [actionsOK430, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39672, in enumeration order. -/
def actions431 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK431 : compactStabilizer (39672 : ActiveMask 5) = actions431 := by
  decide +kernel

theorem maskCount431 : (compactKeysOfMask (39672 : ActiveMask 5)
    (compactStabilizer (39672 : ActiveMask 5))).length = 31 := by
  rw [actionsOK431, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 53 of the active mask enumeration, in canonical order. -/
def maskPart53 : List (ActiveMask 5) := [39663, 39664, 39665, 39666, 39667, 39670, 39671, 39672]
/-- Part 53 of the canonical pattern counts, in the corresponding mask order. -/
def countPart53 : List Nat := [42, 24, 31, 45, 55, 34, 42, 31]

theorem partCheck53 : maskPart53.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart53 := by
  simp only [maskPart53, countPart53, List.map_cons, List.map_nil, maskCount424, maskCount425,
    maskCount426, maskCount427, maskCount428, maskCount429, maskCount430, maskCount431]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part054 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39673, in enumeration order. -/
def actions432 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK432 : compactStabilizer (39673 : ActiveMask 5) = actions432 := by
  decide +kernel

theorem maskCount432 : (compactKeysOfMask (39673 : ActiveMask 5)
    (compactStabilizer (39673 : ActiveMask 5))).length = 39 := by
  rw [actionsOK432, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39674, in enumeration order. -/
def actions433 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK433 : compactStabilizer (39674 : ActiveMask 5) = actions433 := by
  decide +kernel

theorem maskCount433 : (compactKeysOfMask (39674 : ActiveMask 5)
    (compactStabilizer (39674 : ActiveMask 5))).length = 55 := by
  rw [actionsOK433, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39675, in enumeration order. -/
def actions434 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK434 : compactStabilizer (39675 : ActiveMask 5) = actions434 := by
  decide +kernel

theorem maskCount434 : (compactKeysOfMask (39675 : ActiveMask 5)
    (compactStabilizer (39675 : ActiveMask 5))).length = 66 := by
  rw [actionsOK434, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39678, in enumeration order. -/
def actions435 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK435 : compactStabilizer (39678 : ActiveMask 5) = actions435 := by
  decide +kernel

theorem maskCount435 : (compactKeysOfMask (39678 : ActiveMask 5)
    (compactStabilizer (39678 : ActiveMask 5))).length = 42 := by
  rw [actionsOK435, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39679, in enumeration order. -/
def actions436 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK436 : compactStabilizer (39679 : ActiveMask 5) = actions436 := by
  decide +kernel

theorem maskCount436 : (compactKeysOfMask (39679 : ActiveMask 5)
    (compactStabilizer (39679 : ActiveMask 5))).length = 51 := by
  rw [actionsOK436, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount437 : (compactKeysOfMask (39902 : ActiveMask 5)
    (compactStabilizer (39902 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount438 : (compactKeysOfMask (39903 : ActiveMask 5)
    (compactStabilizer (39903 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39918, in enumeration order. -/
def actions439 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6,
    5]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6, 5]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK439 : compactStabilizer (39918 : ActiveMask 5) = actions439 := by
  decide +kernel

theorem maskCount439 : (compactKeysOfMask (39918 : ActiveMask 5)
    (compactStabilizer (39918 : ActiveMask 5))).length = 13 := by
  rw [actionsOK439, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 54 of the active mask enumeration, in canonical order. -/
def maskPart54 : List (ActiveMask 5) := [39673, 39674, 39675, 39678, 39679, 39902, 39903, 39918]
/-- Part 54 of the canonical pattern counts, in the corresponding mask order. -/
def countPart54 : List Nat := [39, 55, 66, 42, 51, 0, 0, 13]

theorem partCheck54 : maskPart54.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart54 := by
  simp only [maskPart54, countPart54, List.map_cons, List.map_nil, maskCount432, maskCount433,
    maskCount434, maskCount435, maskCount436, maskCount437, maskCount438, maskCount439]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part055 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39919, in enumeration order. -/
def actions440 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6,
    5]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6, 5]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK440 : compactStabilizer (39919 : ActiveMask 5) = actions440 := by
  decide +kernel

theorem maskCount440 : (compactKeysOfMask (39919 : ActiveMask 5)
    (compactStabilizer (39919 : ActiveMask 5))).length = 17 := by
  rw [actionsOK440, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39920, in enumeration order. -/
def actions441 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
]

theorem actionsOK441 : compactStabilizer (39920 : ActiveMask 5) = actions441 := by
  decide +kernel

theorem maskCount441 : (compactKeysOfMask (39920 : ActiveMask 5)
    (compactStabilizer (39920 : ActiveMask 5))).length = 18 := by
  rw [actionsOK441, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39921, in enumeration order. -/
def actions442 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
]

theorem actionsOK442 : compactStabilizer (39921 : ActiveMask 5) = actions442 := by
  decide +kernel

theorem maskCount442 : (compactKeysOfMask (39921 : ActiveMask 5)
    (compactStabilizer (39921 : ActiveMask 5))).length = 24 := by
  rw [actionsOK442, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39922, in enumeration order. -/
def actions443 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK443 : compactStabilizer (39922 : ActiveMask 5) = actions443 := by
  decide +kernel

theorem maskCount443 : (compactKeysOfMask (39922 : ActiveMask 5)
    (compactStabilizer (39922 : ActiveMask 5))).length = 39 := by
  rw [actionsOK443, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39923, in enumeration order. -/
def actions444 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK444 : compactStabilizer (39923 : ActiveMask 5) = actions444 := by
  decide +kernel

theorem maskCount444 : (compactKeysOfMask (39923 : ActiveMask 5)
    (compactStabilizer (39923 : ActiveMask 5))).length = 48 := by
  rw [actionsOK444, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39926, in enumeration order. -/
def actions445 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK445 : compactStabilizer (39926 : ActiveMask 5) = actions445 := by
  decide +kernel

theorem maskCount445 : (compactKeysOfMask (39926 : ActiveMask 5)
    (compactStabilizer (39926 : ActiveMask 5))).length = 42 := by
  rw [actionsOK445, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39927, in enumeration order. -/
def actions446 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK446 : compactStabilizer (39927 : ActiveMask 5) = actions446 := by
  decide +kernel

theorem maskCount446 : (compactKeysOfMask (39927 : ActiveMask 5)
    (compactStabilizer (39927 : ActiveMask 5))).length = 51 := by
  rw [actionsOK446, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39934, in enumeration order. -/
def actions447 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
]

theorem actionsOK447 : compactStabilizer (39934 : ActiveMask 5) = actions447 := by
  decide +kernel

theorem maskCount447 : (compactKeysOfMask (39934 : ActiveMask 5)
    (compactStabilizer (39934 : ActiveMask 5))).length = 27 := by
  rw [actionsOK447, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 55 of the active mask enumeration, in canonical order. -/
def maskPart55 : List (ActiveMask 5) := [39919, 39920, 39921, 39922, 39923, 39926, 39927, 39934]
/-- Part 55 of the canonical pattern counts, in the corresponding mask order. -/
def countPart55 : List Nat := [17, 18, 24, 39, 48, 42, 51, 27]

theorem partCheck55 : maskPart55.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart55 := by
  simp only [maskPart55, countPart55, List.map_cons, List.map_nil, maskCount440, maskCount441,
    maskCount442, maskCount443, maskCount444, maskCount445, maskCount446, maskCount447]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part056 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39935, in enumeration order. -/
def actions448 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
]

theorem actionsOK448 : compactStabilizer (39935 : ActiveMask 5) = actions448 := by
  decide +kernel

theorem maskCount448 : (compactKeysOfMask (39935 : ActiveMask 5)
    (compactStabilizer (39935 : ActiveMask 5))).length = 34 := by
  rw [actionsOK448, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount449 : (compactKeysOfMask (40496 : ActiveMask 5)
    (compactStabilizer (40496 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount450 : (compactKeysOfMask (40497 : ActiveMask 5)
    (compactStabilizer (40497 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 40498, in enumeration order. -/
def actions451 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK451 : compactStabilizer (40498 : ActiveMask 5) = actions451 := by
  decide +kernel

theorem maskCount451 : (compactKeysOfMask (40498 : ActiveMask 5)
    (compactStabilizer (40498 : ActiveMask 5))).length = 19 := by
  rw [actionsOK451, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40499, in enumeration order. -/
def actions452 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK452 : compactStabilizer (40499 : ActiveMask 5) = actions452 := by
  decide +kernel

theorem maskCount452 : (compactKeysOfMask (40499 : ActiveMask 5)
    (compactStabilizer (40499 : ActiveMask 5))).length = 25 := by
  rw [actionsOK452, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40502, in enumeration order. -/
def actions453 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK453 : compactStabilizer (40502 : ActiveMask 5) = actions453 := by
  decide +kernel

theorem maskCount453 : (compactKeysOfMask (40502 : ActiveMask 5)
    (compactStabilizer (40502 : ActiveMask 5))).length = 21 := by
  rw [actionsOK453, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40503, in enumeration order. -/
def actions454 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK454 : compactStabilizer (40503 : ActiveMask 5) = actions454 := by
  decide +kernel

theorem maskCount454 : (compactKeysOfMask (40503 : ActiveMask 5)
    (compactStabilizer (40503 : ActiveMask 5))).length = 27 := by
  rw [actionsOK454, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40510, in enumeration order. -/
def actions455 : List CompactAction := [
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

theorem actionsOK455 : compactStabilizer (40510 : ActiveMask 5) = actions455 := by
  decide +kernel

theorem maskCount455 : (compactKeysOfMask (40510 : ActiveMask 5)
    (compactStabilizer (40510 : ActiveMask 5))).length = 16 := by
  rw [actionsOK455, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 56 of the active mask enumeration, in canonical order. -/
def maskPart56 : List (ActiveMask 5) := [39935, 40496, 40497, 40498, 40499, 40502, 40503, 40510]
/-- Part 56 of the canonical pattern counts, in the corresponding mask order. -/
def countPart56 : List Nat := [34, 0, 0, 19, 25, 21, 27, 16]

theorem partCheck56 : maskPart56.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart56 := by
  simp only [maskPart56, countPart56, List.map_cons, List.map_nil, maskCount448, maskCount449,
    maskCount450, maskCount451, maskCount452, maskCount453, maskCount454, maskCount455]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part057 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 40511, in enumeration order. -/
def actions456 : List CompactAction := [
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

theorem actionsOK456 : compactStabilizer (40511 : ActiveMask 5) = actions456 := by
  decide +kernel

theorem maskCount456 : (compactKeysOfMask (40511 : ActiveMask 5)
    (compactStabilizer (40511 : ActiveMask 5))).length = 21 := by
  rw [actionsOK456, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40562, in enumeration order. -/
def actions457 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK457 : compactStabilizer (40562 : ActiveMask 5) = actions457 := by
  decide +kernel

theorem maskCount457 : (compactKeysOfMask (40562 : ActiveMask 5)
    (compactStabilizer (40562 : ActiveMask 5))).length = 16 := by
  rw [actionsOK457, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40563, in enumeration order. -/
def actions458 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK458 : compactStabilizer (40563 : ActiveMask 5) = actions458 := by
  decide +kernel

theorem maskCount458 : (compactKeysOfMask (40563 : ActiveMask 5)
    (compactStabilizer (40563 : ActiveMask 5))).length = 21 := by
  rw [actionsOK458, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40564, in enumeration order. -/
def actions459 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK459 : compactStabilizer (40564 : ActiveMask 5) = actions459 := by
  decide +kernel

theorem maskCount459 : (compactKeysOfMask (40564 : ActiveMask 5)
    (compactStabilizer (40564 : ActiveMask 5))).length = 18 := by
  rw [actionsOK459, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40565, in enumeration order. -/
def actions460 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK460 : compactStabilizer (40565 : ActiveMask 5) = actions460 := by
  decide +kernel

theorem maskCount460 : (compactKeysOfMask (40565 : ActiveMask 5)
    (compactStabilizer (40565 : ActiveMask 5))).length = 23 := by
  rw [actionsOK460, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40566, in enumeration order. -/
def actions461 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK461 : compactStabilizer (40566 : ActiveMask 5) = actions461 := by
  decide +kernel

theorem maskCount461 : (compactKeysOfMask (40566 : ActiveMask 5)
    (compactStabilizer (40566 : ActiveMask 5))).length = 39 := by
  rw [actionsOK461, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40567, in enumeration order. -/
def actions462 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK462 : compactStabilizer (40567 : ActiveMask 5) = actions462 := by
  decide +kernel

theorem maskCount462 : (compactKeysOfMask (40567 : ActiveMask 5)
    (compactStabilizer (40567 : ActiveMask 5))).length = 48 := by
  rw [actionsOK462, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40572, in enumeration order. -/
def actions463 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK463 : compactStabilizer (40572 : ActiveMask 5) = actions463 := by
  decide +kernel

theorem maskCount463 : (compactKeysOfMask (40572 : ActiveMask 5)
    (compactStabilizer (40572 : ActiveMask 5))).length = 27 := by
  rw [actionsOK463, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 57 of the active mask enumeration, in canonical order. -/
def maskPart57 : List (ActiveMask 5) := [40511, 40562, 40563, 40564, 40565, 40566, 40567, 40572]
/-- Part 57 of the canonical pattern counts, in the corresponding mask order. -/
def countPart57 : List Nat := [21, 16, 21, 18, 23, 39, 48, 27]

theorem partCheck57 : maskPart57.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart57 := by
  simp only [maskPart57, countPart57, List.map_cons, List.map_nil, maskCount456, maskCount457,
    maskCount458, maskCount459, maskCount460, maskCount461, maskCount462, maskCount463]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part058 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 40573, in enumeration order. -/
def actions464 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK464 : compactStabilizer (40573 : ActiveMask 5) = actions464 := by
  decide +kernel

theorem maskCount464 : (compactKeysOfMask (40573 : ActiveMask 5)
    (compactStabilizer (40573 : ActiveMask 5))).length = 34 := by
  rw [actionsOK464, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40574, in enumeration order. -/
def actions465 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK465 : compactStabilizer (40574 : ActiveMask 5) = actions465 := by
  decide +kernel

theorem maskCount465 : (compactKeysOfMask (40574 : ActiveMask 5)
    (compactStabilizer (40574 : ActiveMask 5))).length = 34 := by
  rw [actionsOK465, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40575, in enumeration order. -/
def actions466 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK466 : compactStabilizer (40575 : ActiveMask 5) = actions466 := by
  decide +kernel

theorem maskCount466 : (compactKeysOfMask (40575 : ActiveMask 5)
    (compactStabilizer (40575 : ActiveMask 5))).length = 42 := by
  rw [actionsOK466, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40694, in enumeration order. -/
def actions467 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK467 : compactStabilizer (40694 : ActiveMask 5) = actions467 := by
  decide +kernel

theorem maskCount467 : (compactKeysOfMask (40694 : ActiveMask 5)
    (compactStabilizer (40694 : ActiveMask 5))).length = 19 := by
  rw [actionsOK467, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40695, in enumeration order. -/
def actions468 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK468 : compactStabilizer (40695 : ActiveMask 5) = actions468 := by
  decide +kernel

theorem maskCount468 : (compactKeysOfMask (40695 : ActiveMask 5)
    (compactStabilizer (40695 : ActiveMask 5))).length = 24 := by
  rw [actionsOK468, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40698, in enumeration order. -/
def actions469 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK469 : compactStabilizer (40698 : ActiveMask 5) = actions469 := by
  decide +kernel

theorem maskCount469 : (compactKeysOfMask (40698 : ActiveMask 5)
    (compactStabilizer (40698 : ActiveMask 5))).length = 27 := by
  rw [actionsOK469, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40699, in enumeration order. -/
def actions470 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK470 : compactStabilizer (40699 : ActiveMask 5) = actions470 := by
  decide +kernel

theorem maskCount470 : (compactKeysOfMask (40699 : ActiveMask 5)
    (compactStabilizer (40699 : ActiveMask 5))).length = 33 := by
  rw [actionsOK470, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40702, in enumeration order. -/
def actions471 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK471 : compactStabilizer (40702 : ActiveMask 5) = actions471 := by
  decide +kernel

theorem maskCount471 : (compactKeysOfMask (40702 : ActiveMask 5)
    (compactStabilizer (40702 : ActiveMask 5))).length = 37 := by
  rw [actionsOK471, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 58 of the active mask enumeration, in canonical order. -/
def maskPart58 : List (ActiveMask 5) := [40573, 40574, 40575, 40694, 40695, 40698, 40699, 40702]
/-- Part 58 of the canonical pattern counts, in the corresponding mask order. -/
def countPart58 : List Nat := [34, 34, 42, 19, 24, 27, 33, 37]

theorem partCheck58 : maskPart58.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart58 := by
  simp only [maskPart58, countPart58, List.map_cons, List.map_nil, maskCount464, maskCount465,
    maskCount466, maskCount467, maskCount468, maskCount469, maskCount470, maskCount471]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part059 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 40703, in enumeration order. -/
def actions472 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK472 : compactStabilizer (40703 : ActiveMask 5) = actions472 := by
  decide +kernel

theorem maskCount472 : (compactKeysOfMask (40703 : ActiveMask 5)
    (compactStabilizer (40703 : ActiveMask 5))).length = 45 := by
  rw [actionsOK472, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40958, in enumeration order. -/
def actions473 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 4, 2, 5, 6], #[1, 0, 4, 2, 3, 5, 6]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4,
    2, 3, 6, 5]⟩,
  ⟨#[1, 0, 4, 3, 2, 5, 6], #[1, 0, 4, 3, 2, 5, 6]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6,
    5]⟩, ⟨#[1, 0, 4, 2, 3, 5, 6], #[1, 0, 3, 4, 2, 5, 6]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK473 : compactStabilizer (40958 : ActiveMask 5) = actions473 := by
  decide +kernel

theorem maskCount473 : (compactKeysOfMask (40958 : ActiveMask 5)
    (compactStabilizer (40958 : ActiveMask 5))).length = 15 := by
  rw [actionsOK473, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 40959, in enumeration order. -/
def actions474 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6,
    5]⟩, ⟨#[1, 0, 3, 4, 2, 5, 6], #[1, 0, 4, 2, 3, 5, 6]⟩, ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4,
    2, 3, 6, 5]⟩,
  ⟨#[1, 0, 4, 3, 2, 5, 6], #[1, 0, 4, 3, 2, 5, 6]⟩, ⟨#[1, 0, 4, 3, 2, 6, 5], #[1, 0, 4, 3, 2, 6,
    5]⟩, ⟨#[1, 0, 4, 2, 3, 5, 6], #[1, 0, 3, 4, 2, 5, 6]⟩, ⟨#[1, 0, 4, 2, 3, 6, 5], #[1, 0, 3,
    4, 2, 6, 5]⟩
]

theorem actionsOK474 : compactStabilizer (40959 : ActiveMask 5) = actions474 := by
  decide +kernel

theorem maskCount474 : (compactKeysOfMask (40959 : ActiveMask 5)
    (compactStabilizer (40959 : ActiveMask 5))).length = 19 := by
  rw [actionsOK474, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount475 : (compactKeysOfMask (41950 : ActiveMask 5)
    (compactStabilizer (41950 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount476 : (compactKeysOfMask (41951 : ActiveMask 5)
    (compactStabilizer (41951 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount477 : (compactKeysOfMask (41952 : ActiveMask 5)
    (compactStabilizer (41952 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 41953, in enumeration order. -/
def actions478 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4,
    2, 5, 3, 6]⟩,
  ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩, ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3,
    6]⟩, ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩, ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5,
    4, 3, 2, 6]⟩
]

theorem actionsOK478 : compactStabilizer (41953 : ActiveMask 5) = actions478 := by
  decide +kernel

theorem maskCount478 : (compactKeysOfMask (41953 : ActiveMask 5)
    (compactStabilizer (41953 : ActiveMask 5))).length = 14 := by
  rw [actionsOK478, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 41954, in enumeration order. -/
def actions479 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK479 : compactStabilizer (41954 : ActiveMask 5) = actions479 := by
  decide +kernel

theorem maskCount479 : (compactKeysOfMask (41954 : ActiveMask 5)
    (compactStabilizer (41954 : ActiveMask 5))).length = 29 := by
  rw [actionsOK479, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 59 of the active mask enumeration, in canonical order. -/
def maskPart59 : List (ActiveMask 5) := [40703, 40958, 40959, 41950, 41951, 41952, 41953, 41954]
/-- Part 59 of the canonical pattern counts, in the corresponding mask order. -/
def countPart59 : List Nat := [45, 15, 19, 0, 0, 0, 14, 29]

theorem partCheck59 : maskPart59.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart59 := by
  simp only [maskPart59, countPart59, List.map_cons, List.map_nil, maskCount472, maskCount473,
    maskCount474, maskCount475, maskCount476, maskCount477, maskCount478, maskCount479]

end EN.Certificate.ReplayCompact.Counts7
end
