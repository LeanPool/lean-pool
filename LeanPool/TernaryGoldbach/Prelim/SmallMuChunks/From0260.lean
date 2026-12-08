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

theorem w260 : walk 13165068398679 519814 157929 158075 4522341012875444 4522606692031418 2000 =
  some (158547, 158675, 4523527626067282, 4523758716000518) := by
  decide +kernel

theorem c260 : Small.chkStep 13165068398679 1000000000000 1 (519814 + 2000 + 1) = true := by
  decide +kernel

theorem w261 : walk 13168893848291 521814 158547 158675 4523527626067282 4523758716000518 2000 =
  some (159152, 159285, 4524684778942366, 4524925521641005) := by
  decide +kernel

theorem c261 : Small.chkStep 13168893848291 1000000000000 1 (521814 + 2000 + 1) = true := by
  decide +kernel

theorem w262 : walk 13172704719590 523814 159152 159285 4524684778942366 4524925521641005 2000 =
  some (159742, 159911, 4525809051325678, 4526118266304108) := by
  decide +kernel

theorem c262 : Small.chkStep 13172704719590 1000000000000 1 (523814 + 2000 + 1) = true := by
  decide +kernel

theorem w263 : walk 13176501123265 525814 159742 159911 4525809051325678 4526118266304108 2000 =
  some (160353, 160518, 4526968786191289, 4527270551740824) := by
  decide +kernel

theorem c263 : Small.chkStep 13176501123265 1000000000000 1 (525814 + 2000 + 1) = true := by
  decide +kernel

theorem w264 : walk 13180283168751 527814 160353 160518 4526968786191289 4527270551740824 2000 =
  some (160978, 161114, 4528150672326210, 4528397614029872) := by
  decide +kernel

theorem c264 : Small.chkStep 13180283168751 1000000000000 1 (527814 + 2000 + 1) = true := by
  decide +kernel

theorem w265 : walk 13184050964247 529814 160978 161114 4528150672326210 4528397614029872 2000 =
  some (161610, 161698, 4529341298964470, 4529497801713328) := by
  decide +kernel

theorem c265 : Small.chkStep 13184050964247 1000000000000 1 (529814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
