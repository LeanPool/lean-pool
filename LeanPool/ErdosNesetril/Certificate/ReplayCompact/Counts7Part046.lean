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

/- EN.Certificate.ReplayCompact.Counts7Part046 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39415, in enumeration order. -/
def actions368 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1,
    2, 4, 6, 5]⟩,
  ⟨#[0, 3, 2, 1, 4, 5, 6], #[0, 3, 2, 1, 4, 5, 6]⟩, ⟨#[0, 3, 2, 1, 4, 6, 5], #[0, 3, 2, 1, 4, 6,
    5]⟩, ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩, ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3,
    1, 4, 6, 5]⟩
]

theorem actionsOK368 : compactStabilizer (39415 : ActiveMask 5) = actions368 := by
  decide +kernel

theorem maskCount368 : (compactKeysOfMask (39415 : ActiveMask 5)
    (compactStabilizer (39415 : ActiveMask 5))).length = 17 := by
  rw [actionsOK368, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39423, in enumeration order. -/
def actions369 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6,
    5]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4,
    2, 3, 6, 5]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 3, 2, 6, 5], #[0, 1, 4, 3, 2, 6,
    5]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 6, 5], #[0, 1, 3,
    4, 2, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩, ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6,
    5]⟩, ⟨#[0, 2, 3, 4, 1, 5, 6], #[0, 4, 1, 2, 3, 5, 6]⟩, ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1,
    2, 3, 6, 5]⟩,
  ⟨#[0, 2, 4, 3, 1, 5, 6], #[0, 4, 1, 3, 2, 5, 6]⟩, ⟨#[0, 2, 4, 3, 1, 6, 5], #[0, 4, 1, 3, 2, 6,
    5]⟩, ⟨#[0, 2, 4, 1, 3, 5, 6], #[0, 3, 1, 4, 2, 5, 6]⟩, ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1,
    4, 2, 6, 5]⟩,
  ⟨#[0, 3, 2, 1, 4, 5, 6], #[0, 3, 2, 1, 4, 5, 6]⟩, ⟨#[0, 3, 2, 1, 4, 6, 5], #[0, 3, 2, 1, 4, 6,
    5]⟩, ⟨#[0, 3, 2, 4, 1, 5, 6], #[0, 4, 2, 1, 3, 5, 6]⟩, ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2,
    1, 3, 6, 5]⟩,
  ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩, ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3, 1, 4, 6,
    5]⟩, ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩, ⟨#[0, 3, 1, 4, 2, 6, 5], #[0, 2, 4,
    1, 3, 6, 5]⟩,
  ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6,
    5]⟩, ⟨#[0, 3, 4, 2, 1, 5, 6], #[0, 4, 3, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 2, 1, 6, 5], #[0, 4, 3,
    1, 2, 6, 5]⟩,
  ⟨#[0, 4, 2, 3, 1, 5, 6], #[0, 4, 2, 3, 1, 5, 6]⟩, ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6,
    5]⟩, ⟨#[0, 4, 2, 1, 3, 5, 6], #[0, 3, 2, 4, 1, 5, 6]⟩, ⟨#[0, 4, 2, 1, 3, 6, 5], #[0, 3, 2,
    4, 1, 6, 5]⟩,
  ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6,
    5]⟩, ⟨#[0, 4, 3, 1, 2, 5, 6], #[0, 3, 4, 2, 1, 5, 6]⟩, ⟨#[0, 4, 3, 1, 2, 6, 5], #[0, 3, 4,
    2, 1, 6, 5]⟩,
  ⟨#[0, 4, 1, 3, 2, 5, 6], #[0, 2, 4, 3, 1, 5, 6]⟩, ⟨#[0, 4, 1, 3, 2, 6, 5], #[0, 2, 4, 3, 1, 6,
    5]⟩, ⟨#[0, 4, 1, 2, 3, 5, 6], #[0, 2, 3, 4, 1, 5, 6]⟩, ⟨#[0, 4, 1, 2, 3, 6, 5], #[0, 2, 3,
    4, 1, 6, 5]⟩
]

theorem actionsOK369 : compactStabilizer (39423 : ActiveMask 5) = actions369 := by
  decide +kernel

theorem maskCount369 : (compactKeysOfMask (39423 : ActiveMask 5)
    (compactStabilizer (39423 : ActiveMask 5))).length = 11 := by
  rw [actionsOK369, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount370 : (compactKeysOfMask (39441 : ActiveMask 5)
    (compactStabilizer (39441 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount371 : (compactKeysOfMask (39443 : ActiveMask 5)
    (compactStabilizer (39443 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount372 : (compactKeysOfMask (39447 : ActiveMask 5)
    (compactStabilizer (39447 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount373 : (compactKeysOfMask (39455 : ActiveMask 5)
    (compactStabilizer (39455 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount374 : (compactKeysOfMask (39456 : ActiveMask 5)
    (compactStabilizer (39456 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount375 : (compactKeysOfMask (39457 : ActiveMask 5)
    (compactStabilizer (39457 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 46 of the active mask enumeration, in canonical order. -/
def maskPart46 : List (ActiveMask 5) := [39415, 39423, 39441, 39443, 39447, 39455, 39456, 39457]
/-- Part 46 of the canonical pattern counts, in the corresponding mask order. -/
def countPart46 : List Nat := [17, 11, 0, 0, 0, 0, 0, 0]

theorem partCheck46 : maskPart46.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart46 := by
  simp only [maskPart46, countPart46, List.map_cons, List.map_nil, maskCount368, maskCount369,
    maskCount370, maskCount371, maskCount372, maskCount373, maskCount374, maskCount375]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part047 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount376 : (compactKeysOfMask (39458 : ActiveMask 5)
    (compactStabilizer (39458 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39459, in enumeration order. -/
def actions377 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK377 : compactStabilizer (39459 : ActiveMask 5) = actions377 := by
  decide +kernel

theorem maskCount377 : (compactKeysOfMask (39459 : ActiveMask 5)
    (compactStabilizer (39459 : ActiveMask 5))).length = 22 := by
  rw [actionsOK377, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount378 : (compactKeysOfMask (39462 : ActiveMask 5)
    (compactStabilizer (39462 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39463, in enumeration order. -/
def actions379 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK379 : compactStabilizer (39463 : ActiveMask 5) = actions379 := by
  decide +kernel

theorem maskCount379 : (compactKeysOfMask (39463 : ActiveMask 5)
    (compactStabilizer (39463 : ActiveMask 5))).length = 24 := by
  rw [actionsOK379, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount380 : (compactKeysOfMask (39470 : ActiveMask 5)
    (compactStabilizer (39470 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39471, in enumeration order. -/
def actions381 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
]

theorem actionsOK381 : compactStabilizer (39471 : ActiveMask 5) = actions381 := by
  decide +kernel

theorem maskCount381 : (compactKeysOfMask (39471 : ActiveMask 5)
    (compactStabilizer (39471 : ActiveMask 5))).length = 18 := by
  rw [actionsOK381, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount382 : (compactKeysOfMask (39473 : ActiveMask 5)
    (compactStabilizer (39473 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39475, in enumeration order. -/
def actions383 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩, ⟨#[0, 5, 2, 4, 3, 1, 6], #[0, 5, 2,
    4, 3, 1, 6]⟩
]

theorem actionsOK383 : compactStabilizer (39475 : ActiveMask 5) = actions383 := by
  decide +kernel

theorem maskCount383 : (compactKeysOfMask (39475 : ActiveMask 5)
    (compactStabilizer (39475 : ActiveMask 5))).length = 23 := by
  rw [actionsOK383, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 47 of the active mask enumeration, in canonical order. -/
def maskPart47 : List (ActiveMask 5) := [39458, 39459, 39462, 39463, 39470, 39471, 39473, 39475]
/-- Part 47 of the canonical pattern counts, in the corresponding mask order. -/
def countPart47 : List Nat := [0, 22, 0, 24, 0, 18, 0, 23]

theorem partCheck47 : maskPart47.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart47 := by
  simp only [maskPart47, countPart47, List.map_cons, List.map_nil, maskCount376, maskCount377,
    maskCount378, maskCount379, maskCount380, maskCount381, maskCount382, maskCount383]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part048 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39479, in enumeration order. -/
def actions384 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5,
    6]⟩, ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩, ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3,
    2, 4, 1, 6]⟩
]

theorem actionsOK384 : compactStabilizer (39479 : ActiveMask 5) = actions384 := by
  decide +kernel

theorem maskCount384 : (compactKeysOfMask (39479 : ActiveMask 5)
    (compactStabilizer (39479 : ActiveMask 5))).length = 25 := by
  rw [actionsOK384, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39487, in enumeration order. -/
def actions385 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4,
    2, 3, 5, 6]⟩,
  ⟨#[0, 1, 4, 3, 2, 5, 6], #[0, 1, 4, 3, 2, 5, 6]⟩, ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5,
    6]⟩, ⟨#[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 3, 4, 1, 6]⟩, ⟨#[0, 5, 2, 4, 3, 1, 6], #[0, 5, 2,
    4, 3, 1, 6]⟩,
  ⟨#[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 2, 4, 1, 6]⟩, ⟨#[0, 5, 3, 4, 2, 1, 6], #[0, 5, 4, 2, 3, 1,
    6]⟩, ⟨#[0, 5, 4, 3, 2, 1, 6], #[0, 5, 4, 3, 2, 1, 6]⟩, ⟨#[0, 5, 4, 2, 3, 1, 6], #[0, 5, 3,
    4, 2, 1, 6]⟩
]

theorem actionsOK385 : compactStabilizer (39487 : ActiveMask 5) = actions385 := by
  decide +kernel

theorem maskCount385 : (compactKeysOfMask (39487 : ActiveMask 5)
    (compactStabilizer (39487 : ActiveMask 5))).length = 19 := by
  rw [actionsOK385, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount386 : (compactKeysOfMask (39509 : ActiveMask 5)
    (compactStabilizer (39509 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount387 : (compactKeysOfMask (39511 : ActiveMask 5)
    (compactStabilizer (39511 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount388 : (compactKeysOfMask (39516 : ActiveMask 5)
    (compactStabilizer (39516 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount389 : (compactKeysOfMask (39517 : ActiveMask 5)
    (compactStabilizer (39517 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount390 : (compactKeysOfMask (39518 : ActiveMask 5)
    (compactStabilizer (39518 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount391 : (compactKeysOfMask (39519 : ActiveMask 5)
    (compactStabilizer (39519 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 48 of the active mask enumeration, in canonical order. -/
def maskPart48 : List (ActiveMask 5) := [39479, 39487, 39509, 39511, 39516, 39517, 39518, 39519]
/-- Part 48 of the canonical pattern counts, in the corresponding mask order. -/
def countPart48 : List Nat := [25, 19, 0, 0, 0, 0, 0, 0]

theorem partCheck48 : maskPart48.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart48 := by
  simp only [maskPart48, countPart48, List.map_cons, List.map_nil, maskCount384, maskCount385,
    maskCount386, maskCount387, maskCount388, maskCount389, maskCount390, maskCount391]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part049 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39522, in enumeration order. -/
def actions392 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK392 : compactStabilizer (39522 : ActiveMask 5) = actions392 := by
  decide +kernel

theorem maskCount392 : (compactKeysOfMask (39522 : ActiveMask 5)
    (compactStabilizer (39522 : ActiveMask 5))).length = 14 := by
  rw [actionsOK392, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39523, in enumeration order. -/
def actions393 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK393 : compactStabilizer (39523 : ActiveMask 5) = actions393 := by
  decide +kernel

theorem maskCount393 : (compactKeysOfMask (39523 : ActiveMask 5)
    (compactStabilizer (39523 : ActiveMask 5))).length = 19 := by
  rw [actionsOK393, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39524, in enumeration order. -/
def actions394 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩
]

theorem actionsOK394 : compactStabilizer (39524 : ActiveMask 5) = actions394 := by
  decide +kernel

theorem maskCount394 : (compactKeysOfMask (39524 : ActiveMask 5)
    (compactStabilizer (39524 : ActiveMask 5))).length = 16 := by
  rw [actionsOK394, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39525, in enumeration order. -/
def actions395 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩
]

theorem actionsOK395 : compactStabilizer (39525 : ActiveMask 5) = actions395 := by
  decide +kernel

theorem maskCount395 : (compactKeysOfMask (39525 : ActiveMask 5)
    (compactStabilizer (39525 : ActiveMask 5))).length = 21 := by
  rw [actionsOK395, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39526, in enumeration order. -/
def actions396 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK396 : compactStabilizer (39526 : ActiveMask 5) = actions396 := by
  decide +kernel

theorem maskCount396 : (compactKeysOfMask (39526 : ActiveMask 5)
    (compactStabilizer (39526 : ActiveMask 5))).length = 36 := by
  rw [actionsOK396, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39527, in enumeration order. -/
def actions397 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK397 : compactStabilizer (39527 : ActiveMask 5) = actions397 := by
  decide +kernel

theorem maskCount397 : (compactKeysOfMask (39527 : ActiveMask 5)
    (compactStabilizer (39527 : ActiveMask 5))).length = 45 := by
  rw [actionsOK397, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39532, in enumeration order. -/
def actions398 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK398 : compactStabilizer (39532 : ActiveMask 5) = actions398 := by
  decide +kernel

theorem maskCount398 : (compactKeysOfMask (39532 : ActiveMask 5)
    (compactStabilizer (39532 : ActiveMask 5))).length = 24 := by
  rw [actionsOK398, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39533, in enumeration order. -/
def actions399 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK399 : compactStabilizer (39533 : ActiveMask 5) = actions399 := by
  decide +kernel

theorem maskCount399 : (compactKeysOfMask (39533 : ActiveMask 5)
    (compactStabilizer (39533 : ActiveMask 5))).length = 31 := by
  rw [actionsOK399, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 49 of the active mask enumeration, in canonical order. -/
def maskPart49 : List (ActiveMask 5) := [39522, 39523, 39524, 39525, 39526, 39527, 39532, 39533]
/-- Part 49 of the canonical pattern counts, in the corresponding mask order. -/
def countPart49 : List Nat := [14, 19, 16, 21, 36, 45, 24, 31]

theorem partCheck49 : maskPart49.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart49 := by
  simp only [maskPart49, countPart49, List.map_cons, List.map_nil, maskCount392, maskCount393,
    maskCount394, maskCount395, maskCount396, maskCount397, maskCount398, maskCount399]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part050 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39534, in enumeration order. -/
def actions400 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK400 : compactStabilizer (39534 : ActiveMask 5) = actions400 := by
  decide +kernel

theorem maskCount400 : (compactKeysOfMask (39534 : ActiveMask 5)
    (compactStabilizer (39534 : ActiveMask 5))).length = 31 := by
  rw [actionsOK400, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39535, in enumeration order. -/
def actions401 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK401 : compactStabilizer (39535 : ActiveMask 5) = actions401 := by
  decide +kernel

theorem maskCount401 : (compactKeysOfMask (39535 : ActiveMask 5)
    (compactStabilizer (39535 : ActiveMask 5))).length = 39 := by
  rw [actionsOK401, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39536, in enumeration order. -/
def actions402 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK402 : compactStabilizer (39536 : ActiveMask 5) = actions402 := by
  decide +kernel

theorem maskCount402 : (compactKeysOfMask (39536 : ActiveMask 5)
    (compactStabilizer (39536 : ActiveMask 5))).length = 22 := by
  rw [actionsOK402, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39537, in enumeration order. -/
def actions403 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK403 : compactStabilizer (39537 : ActiveMask 5) = actions403 := by
  decide +kernel

theorem maskCount403 : (compactKeysOfMask (39537 : ActiveMask 5)
    (compactStabilizer (39537 : ActiveMask 5))).length = 29 := by
  rw [actionsOK403, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39538, in enumeration order. -/
def actions404 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK404 : compactStabilizer (39538 : ActiveMask 5) = actions404 := by
  decide +kernel

theorem maskCount404 : (compactKeysOfMask (39538 : ActiveMask 5)
    (compactStabilizer (39538 : ActiveMask 5))).length = 29 := by
  rw [actionsOK404, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39539, in enumeration order. -/
def actions405 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK405 : compactStabilizer (39539 : ActiveMask 5) = actions405 := by
  decide +kernel

theorem maskCount405 : (compactKeysOfMask (39539 : ActiveMask 5)
    (compactStabilizer (39539 : ActiveMask 5))).length = 37 := by
  rw [actionsOK405, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39540, in enumeration order. -/
def actions406 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK406 : compactStabilizer (39540 : ActiveMask 5) = actions406 := by
  decide +kernel

theorem maskCount406 : (compactKeysOfMask (39540 : ActiveMask 5)
    (compactStabilizer (39540 : ActiveMask 5))).length = 36 := by
  rw [actionsOK406, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39541, in enumeration order. -/
def actions407 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK407 : compactStabilizer (39541 : ActiveMask 5) = actions407 := by
  decide +kernel

theorem maskCount407 : (compactKeysOfMask (39541 : ActiveMask 5)
    (compactStabilizer (39541 : ActiveMask 5))).length = 45 := by
  rw [actionsOK407, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 50 of the active mask enumeration, in canonical order. -/
def maskPart50 : List (ActiveMask 5) := [39534, 39535, 39536, 39537, 39538, 39539, 39540, 39541]
/-- Part 50 of the canonical pattern counts, in the corresponding mask order. -/
def countPart50 : List Nat := [31, 39, 22, 29, 29, 37, 36, 45]

theorem partCheck50 : maskPart50.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart50 := by
  simp only [maskPart50, countPart50, List.map_cons, List.map_nil, maskCount400, maskCount401,
    maskCount402, maskCount403, maskCount404, maskCount405, maskCount406, maskCount407]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part051 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 39542, in enumeration order. -/
def actions408 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK408 : compactStabilizer (39542 : ActiveMask 5) = actions408 := by
  decide +kernel

theorem maskCount408 : (compactKeysOfMask (39542 : ActiveMask 5)
    (compactStabilizer (39542 : ActiveMask 5))).length = 45 := by
  rw [actionsOK408, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39543, in enumeration order. -/
def actions409 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK409 : compactStabilizer (39543 : ActiveMask 5) = actions409 := by
  decide +kernel

theorem maskCount409 : (compactKeysOfMask (39543 : ActiveMask 5)
    (compactStabilizer (39543 : ActiveMask 5))).length = 55 := by
  rw [actionsOK409, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39548, in enumeration order. -/
def actions410 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK410 : compactStabilizer (39548 : ActiveMask 5) = actions410 := by
  decide +kernel

theorem maskCount410 : (compactKeysOfMask (39548 : ActiveMask 5)
    (compactStabilizer (39548 : ActiveMask 5))).length = 31 := by
  rw [actionsOK410, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39549, in enumeration order. -/
def actions411 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK411 : compactStabilizer (39549 : ActiveMask 5) = actions411 := by
  decide +kernel

theorem maskCount411 : (compactKeysOfMask (39549 : ActiveMask 5)
    (compactStabilizer (39549 : ActiveMask 5))).length = 39 := by
  rw [actionsOK411, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39550, in enumeration order. -/
def actions412 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK412 : compactStabilizer (39550 : ActiveMask 5) = actions412 := by
  decide +kernel

theorem maskCount412 : (compactKeysOfMask (39550 : ActiveMask 5)
    (compactStabilizer (39550 : ActiveMask 5))).length = 39 := by
  rw [actionsOK412, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39551, in enumeration order. -/
def actions413 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK413 : compactStabilizer (39551 : ActiveMask 5) = actions413 := by
  decide +kernel

theorem maskCount413 : (compactKeysOfMask (39551 : ActiveMask 5)
    (compactStabilizer (39551 : ActiveMask 5))).length = 48 := by
  rw [actionsOK413, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount414 : (compactKeysOfMask (39639 : ActiveMask 5)
    (compactStabilizer (39639 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount415 : (compactKeysOfMask (39642 : ActiveMask 5)
    (compactStabilizer (39642 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 51 of the active mask enumeration, in canonical order. -/
def maskPart51 : List (ActiveMask 5) := [39542, 39543, 39548, 39549, 39550, 39551, 39639, 39642]
/-- Part 51 of the canonical pattern counts, in the corresponding mask order. -/
def countPart51 : List Nat := [45, 55, 31, 39, 39, 48, 0, 0]

theorem partCheck51 : maskPart51.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart51 := by
  simp only [maskPart51, countPart51, List.map_cons, List.map_nil, maskCount408, maskCount409,
    maskCount410, maskCount411, maskCount412, maskCount413, maskCount414, maskCount415]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part052 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount416 : (compactKeysOfMask (39643 : ActiveMask 5)
    (compactStabilizer (39643 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount417 : (compactKeysOfMask (39646 : ActiveMask 5)
    (compactStabilizer (39646 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount418 : (compactKeysOfMask (39647 : ActiveMask 5)
    (compactStabilizer (39647 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 39654, in enumeration order. -/
def actions419 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK419 : compactStabilizer (39654 : ActiveMask 5) = actions419 := by
  decide +kernel

theorem maskCount419 : (compactKeysOfMask (39654 : ActiveMask 5)
    (compactStabilizer (39654 : ActiveMask 5))).length = 17 := by
  rw [actionsOK419, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39655, in enumeration order. -/
def actions420 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK420 : compactStabilizer (39655 : ActiveMask 5) = actions420 := by
  decide +kernel

theorem maskCount420 : (compactKeysOfMask (39655 : ActiveMask 5)
    (compactStabilizer (39655 : ActiveMask 5))).length = 22 := by
  rw [actionsOK420, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39658, in enumeration order. -/
def actions421 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2, 4, 3, 6, 5]⟩
]

theorem actionsOK421 : compactStabilizer (39658 : ActiveMask 5) = actions421 := by
  decide +kernel

theorem maskCount421 : (compactKeysOfMask (39658 : ActiveMask 5)
    (compactStabilizer (39658 : ActiveMask 5))).length = 25 := by
  rw [actionsOK421, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39659, in enumeration order. -/
def actions422 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2, 4, 3, 6, 5]⟩
]

theorem actionsOK422 : compactStabilizer (39659 : ActiveMask 5) = actions422 := by
  decide +kernel

theorem maskCount422 : (compactKeysOfMask (39659 : ActiveMask 5)
    (compactStabilizer (39659 : ActiveMask 5))).length = 31 := by
  rw [actionsOK422, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 39662, in enumeration order. -/
def actions423 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
]

theorem actionsOK423 : compactStabilizer (39662 : ActiveMask 5) = actions423 := by
  decide +kernel

theorem maskCount423 : (compactKeysOfMask (39662 : ActiveMask 5)
    (compactStabilizer (39662 : ActiveMask 5))).length = 34 := by
  rw [actionsOK423, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 52 of the active mask enumeration, in canonical order. -/
def maskPart52 : List (ActiveMask 5) := [39643, 39646, 39647, 39654, 39655, 39658, 39659, 39662]
/-- Part 52 of the canonical pattern counts, in the corresponding mask order. -/
def countPart52 : List Nat := [0, 0, 0, 17, 22, 25, 31, 34]

theorem partCheck52 : maskPart52.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart52 := by
  simp only [maskPart52, countPart52, List.map_cons, List.map_nil, maskCount416, maskCount417,
    maskCount418, maskCount419, maskCount420, maskCount421, maskCount422, maskCount423]

end EN.Certificate.ReplayCompact.Counts7
end
