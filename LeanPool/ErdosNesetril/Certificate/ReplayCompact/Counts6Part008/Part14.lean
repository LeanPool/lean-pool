/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks112To115
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks116To119

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- Part 14 of the active mask enumeration, in canonical order. -/
def maskPart14 : List (ActiveMask 4) := [2046, 2047, 4060, 4061, 4063, 4095, 5871, 5872]
/-- Part 14 of the canonical pattern counts, in the corresponding mask order. -/
def countPart14 : List Nat := [125, 155, 11, 60, 72, 39, 0, 0]

theorem partCheck14 : maskPart14.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart14 := by
  simp only [maskPart14, countPart14, List.map_cons, List.map_nil, maskCount112,
    maskCount113, maskCount114, maskCount115, maskCount116, maskCount117,
    maskCount118, maskCount119]


end EN.Certificate.ReplayCompact.Counts6
