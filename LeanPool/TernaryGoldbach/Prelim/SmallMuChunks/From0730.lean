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

theorem w730 : walk 14195189373117 1459814 443703 443762 4836330893123584 4836372870707094 2000 =
  some (444293, 444390, 4836734783400418, 4836802760281072) := by
  decide +kernel

theorem c730 : Small.chkStep 14195189373117 1000000000000 1 (1459814 + 2000 + 1) = true := by
  decide +kernel

theorem w731 : walk 14196556600218 1461814 444293 444390 4836734783400418 4836802760281072 2000 =
  some (444914, 444981, 4837159305986430, 4837206778230308) := by
  decide +kernel

theorem c731 : Small.chkStep 14196556600218 1000000000000 1 (1461814 + 2000 + 1) = true := by
  decide +kernel

theorem w732 : walk 14197921960561 1463814 444914 444981 4837159305986430 4837206778230308 2000 =
  some (445517, 445596, 4837570962954214, 4837626624549142) := by
  decide +kernel

theorem c732 : Small.chkStep 14197921960561 1000000000000 1 (1463814 + 2000 + 1) = true := by
  decide +kernel

theorem w733 : walk 14199285459236 1465814 445517 445596 4837570962954214 4837626624549142 2000 =
  some (446126, 446201, 4837986144108933, 4838039086275269) := by
  decide +kernel

theorem c733 : Small.chkStep 14199285459236 1000000000000 1 (1465814 + 2000 + 1) = true := by
  decide +kernel

theorem w734 : walk 14200647101315 1467814 446126 446201 4837986144108933 4838039086275269 2000 =
  some (446736, 446802, 4838401445419110, 4838448260510137) := by
  decide +kernel

theorem c734 : Small.chkStep 14200647101315 1000000000000 1 (1467814 + 2000 + 1) = true := by
  decide +kernel

theorem w735 : walk 14202006891844 1469814 446736 446802 4838401445419110 4838448260510137 2000 =
  some (447379, 447382, 4838838622980236, 4838842594053236) := by
  decide +kernel

theorem c735 : Small.chkStep 14202006891844 1000000000000 1 (1469814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
