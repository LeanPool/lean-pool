/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayPentagonProfile

/-! Check canonical pattern keys for masks that admit a pentagon extension. -/

@[expose] public section

/- EN.Certificate.ReplayPentagon.Pentagon2Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon2

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 0)
    (compactStabilizer (0 : ActiveMask 0))).length = 0 := by
  decide +kernel

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 0)
    (compactStabilizer (1 : ActiveMask 0))).length = 1 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts2.actionsOK1]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon2
end

/- EN.Certificate.ReplayPentagon.Pentagon3Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon3

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 1)
    (compactStabilizer (0 : ActiveMask 1))).length = 0 := by
  decide +kernel

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 1)
    (compactStabilizer (1 : ActiveMask 1))).length = 0 := by
  decide +kernel

theorem zeroCount2 : (compactPentagonKeysOfMask (3 : ActiveMask 1)
    (compactStabilizer (3 : ActiveMask 1))).length = 2 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts3.actionsOK2]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon3
end

/- EN.Certificate.ReplayPentagon.Pentagon4Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon4

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 2)
    (compactStabilizer (0 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 2)
    (compactStabilizer (1 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem zeroCount2 : (compactPentagonKeysOfMask (3 : ActiveMask 2)
    (compactStabilizer (3 : ActiveMask 2))).length = 0 := by
  decide +kernel

theorem zeroCount3 : (compactPentagonKeysOfMask (7 : ActiveMask 2)
    (compactStabilizer (7 : ActiveMask 2))).length = 2 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts4.actionsOK3]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon4
end

/- EN.Certificate.ReplayPentagon.Pentagon4Part01 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon4

theorem zeroCount4 : (compactPentagonKeysOfMask (13 : ActiveMask 2)
    (compactStabilizer (13 : ActiveMask 2))).length = 4 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts4.actionsOK6]
  decide +kernel

theorem zeroCount5 : (compactPentagonKeysOfMask (30 : ActiveMask 2)
    (compactStabilizer (30 : ActiveMask 2))).length = 3 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts4.actionsOK8]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon4
end

/- EN.Certificate.ReplayPentagon.Pentagon5Part00 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon5

theorem zeroCount0 : (compactPentagonKeysOfMask (0 : ActiveMask 3)
    (compactStabilizer (0 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem zeroCount1 : (compactPentagonKeysOfMask (1 : ActiveMask 3)
    (compactStabilizer (1 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem zeroCount2 : (compactPentagonKeysOfMask (3 : ActiveMask 3)
    (compactStabilizer (3 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem zeroCount3 : (compactPentagonKeysOfMask (7 : ActiveMask 3)
    (compactStabilizer (7 : ActiveMask 3))).length = 0 := by
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon5
end

/- EN.Certificate.ReplayPentagon.Pentagon5Part01 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon5

theorem zeroCount4 : (compactPentagonKeysOfMask (15 : ActiveMask 3)
    (compactStabilizer (15 : ActiveMask 3))).length = 2 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts5.actionsOK4]
  decide +kernel

theorem zeroCount5 : (compactPentagonKeysOfMask (29 : ActiveMask 3)
    (compactStabilizer (29 : ActiveMask 3))).length = 7 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts5.actionsOK10]
  decide +kernel

theorem zeroCount6 : (compactPentagonKeysOfMask (54 : ActiveMask 3)
    (compactStabilizer (54 : ActiveMask 3))).length = 0 := by
  decide +kernel

theorem zeroCount7 : (compactPentagonKeysOfMask (62 : ActiveMask 3)
    (compactStabilizer (62 : ActiveMask 3))).length = 9 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts5.actionsOK16]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon5
end

/- EN.Certificate.ReplayPentagon.Pentagon5Part02 -/
section
namespace EN.Certificate.ReplayPentagon.Pentagon5

theorem zeroCount8 : (compactPentagonKeysOfMask (126 : ActiveMask 3)
    (compactStabilizer (126 : ActiveMask 3))).length = 4 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts5.actionsOK18]
  decide +kernel

theorem zeroCount9 : (compactPentagonKeysOfMask (220 : ActiveMask 3)
    (compactStabilizer (220 : ActiveMask 3))).length = 3 := by
  rw [← compactZeroKeysOfMask_eq, ReplayCompact.Counts5.actionsOK26]
  decide +kernel

end EN.Certificate.ReplayPentagon.Pentagon5
end
