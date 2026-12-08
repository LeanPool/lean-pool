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

theorem w390 : walk 13569373419412 779814 237030 237038 4645765179472612 4645757725745427 2000 =
  some (237647, 237638, 4646555390404281, 4646526150694851) := by
  decide +kernel

theorem c390 : Small.chkStep 13569373419412 1000000000000 1 (779814 + 2000 + 1) = true := by
  decide +kernel

theorem w391 : walk 13571928302862 781814 237647 237638 4646555390404281 4646526150694851 2000 =
  some (238233, 238273, 4647303955005057, 4647337337049666) := by
  decide +kernel

theorem c391 : Small.chkStep 13571928302862 1000000000000 1 (781814 + 2000 + 1) = true := by
  decide +kernel

theorem w392 : walk 13574476675514 783814 238233 238273 4647303955005057 4647337337049666 2000 =
  some (238853, 238864, 4648093968601833, 4648090360707604) := by
  decide +kernel

theorem c392 : Small.chkStep 13574476675514 1000000000000 1 (783814 + 2000 + 1) = true := by
  decide +kernel

theorem w393 : walk 13577018570466 785814 238853 238864 4648093968601833 4648090360707604 2000 =
  some (239487, 239453, 4648899771443525, 4648838926535256) := by
  decide +kernel

theorem c393 : Small.chkStep 13577018570466 1000000000000 1 (785814 + 2000 + 1) = true := by
  decide +kernel

theorem w394 : walk 13579554020567 787814 239487 239453 4648899771443525 4648838926535256 2000 =
  some (240075, 240078, 4649645183026650, 4649631265410662) := by
  decide +kernel

theorem c394 : Small.chkStep 13579554020567 1000000000000 1 (787814 + 2000 + 1) = true := by
  decide +kernel

theorem w395 : walk 13582083058416 789814 240075 240078 4649645183026650 4649631265410662 2000 =
  some (240695, 240673, 4650429180686728, 4650383656400492) := by
  decide +kernel

theorem c395 : Small.chkStep 13582083058416 1000000000000 1 (789814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
