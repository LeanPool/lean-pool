/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

/- EN.Certificate.ReplayPentagon.Pentagon6Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon6

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 4)
    (compactStabilizer (0 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 4)
    (compactStabilizer (1 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem zeroCount2 : (compactPentagonKeysOfMask (3 : ActiveMask 4)
    (compactStabilizer (3 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem zeroCount3 : (compactPentagonKeysOfMask (7 : ActiveMask 4)
    (compactStabilizer (7 : ActiveMask 4))).length = 0 := by
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon6
end

/- EN.Certificate.ReplayPentagon.Pentagon6Part01 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon6

theorem zeroCount4 : (compactPentagonKeysOfMask (15 : ActiveMask 4)
    (compactStabilizer (15 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem zeroCount5 : (compactPentagonKeysOfMask (31 : ActiveMask 4)
    (compactStabilizer (31 : ActiveMask 4))).length = 2 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK5]
  decide +kernel

theorem zeroCount6 : (compactPentagonKeysOfMask (61 : ActiveMask 4)
    (compactStabilizer (61 : ActiveMask 4))).length = 7 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK14]
  decide +kernel

theorem zeroCount7 : (compactPentagonKeysOfMask (102 : ActiveMask 4)
    (compactStabilizer (102 : ActiveMask 4))).length = 0 := by
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon6
end

/- EN.Certificate.ReplayPentagon.Pentagon6Part02 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon6

theorem zeroCount8 : (compactPentagonKeysOfMask (121 : ActiveMask 4)
    (compactStabilizer (121 : ActiveMask 4))).length = 5 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK23]
  decide +kernel

theorem zeroCount9 : (compactPentagonKeysOfMask (126 : ActiveMask 4)
    (compactStabilizer (126 : ActiveMask 4))).length = 10 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK26]
  decide +kernel

theorem zeroCount10 : (compactPentagonKeysOfMask (238 : ActiveMask 4)
    (compactStabilizer (238 : ActiveMask 4))).length = 0 := by
  decide +kernel

theorem zeroCount11 : (compactPentagonKeysOfMask (254 : ActiveMask 4)
    (compactStabilizer (254 : ActiveMask 4))).length = 9 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK32]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon6
end

/- EN.Certificate.ReplayPentagon.Pentagon6Part03 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon6

theorem zeroCount12 : (compactPentagonKeysOfMask (510 : ActiveMask 4)
    (compactStabilizer (510 : ActiveMask 4))).length = 4 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK34]
  decide +kernel

theorem zeroCount13 : (compactPentagonKeysOfMask (954 : ActiveMask 4)
    (compactStabilizer (954 : ActiveMask 4))).length = 11 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK79]
  decide +kernel

theorem zeroCount14 : (compactPentagonKeysOfMask (956 : ActiveMask 4)
    (compactStabilizer (956 : ActiveMask 4))).length = 11 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK81]
  decide +kernel

theorem zeroCount15 : (compactPentagonKeysOfMask (2012 : ActiveMask 4)
    (compactStabilizer (2012 : ActiveMask 4))).length = 8 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK108]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon6
end

/- EN.Certificate.ReplayPentagon.Pentagon6Part04 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon6

theorem zeroCount16 : (compactPentagonKeysOfMask (4060 : ActiveMask 4)
    (compactStabilizer (4060 : ActiveMask 4))).length = 3 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts6.actionsOK114]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon6
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 5)
    (compactStabilizer (0 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount0

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 5)
    (compactStabilizer (1 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount1

theorem zeroCount2 : (compactPentagonKeysOfMask (3 : ActiveMask 5)
    (compactStabilizer (3 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount2

theorem zeroCount3 : (compactPentagonKeysOfMask (7 : ActiveMask 5)
    (compactStabilizer (7 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount3

end EN.Certificate.ReplayPentagon.Pentagon7
end

/- EN.Certificate.ReplayPentagon.Pentagon7Part01 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon7

theorem zeroCount4 : (compactPentagonKeysOfMask (15 : ActiveMask 5)
    (compactStabilizer (15 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount4

theorem zeroCount5 : (compactPentagonKeysOfMask (31 : ActiveMask 5)
    (compactStabilizer (31 : ActiveMask 5))).length = 0 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount5

theorem zeroCount6 : (compactPentagonKeysOfMask (63 : ActiveMask 5)
    (compactStabilizer (63 : ActiveMask 5))).length = 2 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount6

theorem zeroCount7 : (compactPentagonKeysOfMask (125 : ActiveMask 5)
    (compactStabilizer (125 : ActiveMask 5))).length = 7 := by
  rw [← compactZeroKeysOfMask_eq, ← compactKeysOfMask_seven_eq]
  exact ReplayCompact.Counts7.maskCount18

end EN.Certificate.ReplayPentagon.Pentagon7
end
