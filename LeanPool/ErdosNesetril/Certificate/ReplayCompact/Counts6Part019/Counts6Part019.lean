/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask155Count
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask152
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask153
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019.Mask154

/-! Check the canonical pattern counts of part 19 on 6 active vertices. -/

@[expose] public section

namespace EN.Certificate.ReplayCompact.Counts6
/-- Part 19 of the active mask enumeration, in canonical order. -/
def maskPart19 : List (ActiveMask 4) := [15870, 15871, 16383, 32767]
/-- Part 19 of the canonical pattern counts, in the corresponding mask order. -/
def countPart19 : List Nat := [21, 68, 42, 10]

theorem partCheck19 : maskPart19.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart19 := by
  simp only [maskPart19, countPart19, List.map_cons, List.map_nil, maskCount152, maskCount153,
    maskCount154, maskCount155]

end EN.Certificate.ReplayCompact.Counts6
