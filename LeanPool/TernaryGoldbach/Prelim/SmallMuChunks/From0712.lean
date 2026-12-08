/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuWalk

/-!
# Kernel replay of a segment of the Möbius-sum certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMu

theorem w712 : walk 14170254138840 1423814 432817 432752 4828780610219851 4828735892567317 2000 =
  some (433427, 433358, 4829208732391856, 4829161215107367) := by
  decide +kernel

theorem c712 : Small.chkStep 14170254138840 1000000000000 1 (1423814 + 2000 + 1) = true := by
  decide +kernel

theorem w713 : walk 14171655862488 1425814 433427 433358 4829208732391856 4829161215107367 2000 =
  some (434028, 433974, 4829629946828450, 4829592951664926) := by
  decide +kernel

theorem c713 : Small.chkStep 14171655862488 1000000000000 1 (1425814 + 2000 + 1) = true := by
  decide +kernel

theorem w714 : walk 14173055624057 1427814 434028 433974 4829629946828450 4829592951664926 2000 =
  some (434617, 434603, 4830042180766144, 4830033174330940) := by
  decide +kernel

theorem c714 : Small.chkStep 14173055624057 1000000000000 1 (1427814 + 2000 + 1) = true := by
  decide +kernel

theorem w715 : walk 14174453429032 1429814 434617 434603 4830042180766144 4830033174330940 2000 =
  some (435215, 435225, 4830460128703594, 4830467886803997) := by
  decide +kernel

theorem c715 : Small.chkStep 14174453429032 1000000000000 1 (1429814 + 2000 + 1) = true := by
  decide +kernel

theorem w716 : walk 14175849282876 1431814 435215 435225 4830460128703594 4830467886803997 2000 =
  some (435810, 435847, 4830875385615133, 4830902006090044) := by
  decide +kernel

theorem c716 : Small.chkStep 14175849282876 1000000000000 1 (1431814 + 2000 + 1) = true := by
  decide +kernel

theorem w717 : walk 14177243191027 1433814 435810 435847 4830875385615133 4830902006090044 2000 =
  some (436406, 436467, 4831290774699313, 4831334114359055) := by
  decide +kernel

theorem c717 : Small.chkStep 14177243191027 1000000000000 1 (1433814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
