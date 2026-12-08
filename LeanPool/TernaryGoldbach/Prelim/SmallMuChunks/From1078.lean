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

theorem w1078 : walk 14584606694421 2155814 655059 655520 4954746184527608 4954962903040067 2000 =
  some (655661, 656138, 4955025301948096, 4955249434844772) := by
  decide +kernel

theorem c1078 : Small.chkStep 14584606694421 1000000000000 1 (2155814 + 2000 + 1) = true := by
  decide +kernel

theorem w1079 : walk 14585533128666 2157814 655661 656138 4955025301948096 4955249434844772 2000 =
  some (656264, 656753, 4955304618472516, 4955534316600916) := by
  decide +kernel

theorem c1079 : Small.chkStep 14585533128666 1000000000000 1 (2157814 + 2000 + 1) = true := by
  decide +kernel

theorem w1080 : walk 14585866434998 2159814 656264 656753 4955304618472516 4955534316600916 720 =
  some (656477, 656975, 4955403221764435, 4955637085844125) := by
  decide +kernel

theorem c1080 : Small.chkStep 14585866434998 1000000000000 1 (2159814 + 720 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
