/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks144To147
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks148To151

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- Part 18 of the active mask enumeration, in canonical order. -/
def maskPart18 : List (ActiveMask 4) := [7100, 7101, 7103, 7166, 7167, 8157, 8159, 8191]
/-- Part 18 of the canonical pattern counts, in the corresponding mask order. -/
def countPart18 : List Nat := [35, 196, 246, 134, 162, 87, 190, 99]

theorem partCheck18 : maskPart18.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart18 := by
  simp only [maskPart18, countPart18, List.map_cons, List.map_nil, maskCount144,
    maskCount145, maskCount146, maskCount147, maskCount148, maskCount149,
    maskCount150, maskCount151]


end EN.Certificate.ReplayCompact.Counts6
