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

theorem w654 : walk 14085396464650 1307814 397480 397569 4802894461933510 4802958795882653 2000 =
  some (398098, 398174, 4803366644016807, 4803421043494297) := by
  decide +kernel

theorem c654 : Small.chkStep 14085396464650 1000000000000 1 (1307814 + 2000 + 1) = true := by
  decide +kernel

theorem w655 : walk 14086922233266 1309814 398098 398174 4803366644016807 4803421043494297 2000 =
  some (398696, 398785, 4803822842960672, 4803887171711520) := by
  decide +kernel

theorem c655 : Small.chkStep 14086922233266 1000000000000 1 (1309814 + 2000 + 1) = true := by
  decide +kernel

theorem w656 : walk 14088445677458 1311814 398696 398785 4803822842960672 4803887171711520 2000 =
  some (399316, 399378, 4804295110580491, 4804338874813141) := by
  decide +kernel

theorem c656 : Small.chkStep 14088445677458 1000000000000 1 (1311814 + 2000 + 1) = true := by
  decide +kernel

theorem w657 : walk 14089966804297 1313814 399316 399378 4804295110580491 4804338874813141 2000 =
  some (399895, 400015, 4804735469933547, 4804823359758035) := by
  decide +kernel

theorem c657 : Small.chkStep 14089966804297 1000000000000 1 (1313814 + 2000 + 1) = true := by
  decide +kernel

theorem w658 : walk 14091485620824 1315814 399895 400015 4804735469933547 4804823359758035 2000 =
  some (400484, 400642, 4805182763999993, 4805299506780706) := by
  decide +kernel

theorem c658 : Small.chkStep 14091485620824 1000000000000 1 (1315814 + 2000 + 1) = true := by
  decide +kernel

theorem w659 : walk 14093002134045 1317814 400484 400642 4805182763999993 4805299506780706 2000 =
  some (401121, 401222, 4805665774382796, 4805739297580781) := by
  decide +kernel

theorem c659 : Small.chkStep 14093002134045 1000000000000 1 (1317814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
