/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part078
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

/- EN.Certificate.ReplayPentagon.Pentagon7Part02 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount8 : (compactPentagonKeysOfMask (198 : ActiveMask 5)
    (compactStabilizer (198 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount20

theorem zeroCount9 : (compactPentagonKeysOfMask (249 : ActiveMask 5)
    (compactStabilizer (249 : ActiveMask 5))).length = 8 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount33

theorem zeroCount10 : (compactPentagonKeysOfMask (254 : ActiveMask 5)
    (compactStabilizer (254 : ActiveMask 5))).length = 10 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount36

theorem zeroCount11 : (compactPentagonKeysOfMask (462 : ActiveMask 5)
    (compactStabilizer (462 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount38

end EN.Certificate.ReplayPentagon.Pentagon7
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part03 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount12 : (compactPentagonKeysOfMask (510 : ActiveMask 5)
    (compactStabilizer (510 : ActiveMask 5))).length = 10 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount48

theorem zeroCount13 : (compactPentagonKeysOfMask (990 : ActiveMask 5)
    (compactStabilizer (990 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount50

theorem zeroCount14 : (compactPentagonKeysOfMask (1022 : ActiveMask 5)
    (compactStabilizer (1022 : ActiveMask 5))).length = 9 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount54

theorem zeroCount15 : (compactPentagonKeysOfMask (2046 : ActiveMask 5)
    (compactStabilizer (2046 : ActiveMask 5))).length = 4 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount56

end EN.Certificate.ReplayPentagon.Pentagon7
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part04 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount16 : (compactPentagonKeysOfMask (3962 : ActiveMask 5)
    (compactStabilizer (3962 : ActiveMask 5))).length = 11 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount181

theorem zeroCount17 : (compactPentagonKeysOfMask (3964 : ActiveMask 5)
    (compactStabilizer (3964 : ActiveMask 5))).length = 11 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount183

theorem zeroCount18 : (compactPentagonKeysOfMask (6579 : ActiveMask 5)
    (compactStabilizer (6579 : ActiveMask 5))).length = 12 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount195

theorem zeroCount19 : (compactPentagonKeysOfMask (7804 : ActiveMask 5)
    (compactStabilizer (7804 : ActiveMask 5))).length = 12 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount294

end EN.Certificate.ReplayPentagon.Pentagon7
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part05 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount20 : (compactPentagonKeysOfMask (8124 : ActiveMask 5)
    (compactStabilizer (8124 : ActiveMask 5))).length = 15 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount317

theorem zeroCount21 : (compactPentagonKeysOfMask (15260 : ActiveMask 5)
    (compactStabilizer (15260 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount323

theorem zeroCount22 : (compactPentagonKeysOfMask (15292 : ActiveMask 5)
    (compactStabilizer (15292 : ActiveMask 5))).length = 11 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount329

theorem zeroCount23 : (compactPentagonKeysOfMask (16316 : ActiveMask 5)
    (compactStabilizer (16316 : ActiveMask 5))).length = 13 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount349

end EN.Certificate.ReplayPentagon.Pentagon7
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part06 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount24 : (compactPentagonKeysOfMask (32700 : ActiveMask 5)
    (compactStabilizer (32700 : ActiveMask 5))).length = 4 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount355

theorem zeroCount25 : (compactPentagonKeysOfMask (61112 : ActiveMask 5)
    (compactStabilizer (61112 : ActiveMask 5))).length = 13 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount760

end EN.Certificate.ReplayPentagon.Pentagon7
end
