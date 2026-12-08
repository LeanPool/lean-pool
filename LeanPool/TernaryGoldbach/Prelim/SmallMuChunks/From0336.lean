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

theorem w336 : walk 13420710872267 671814 204335 204091 4600635959409734 4600280584646024 2000 =
  some (204919, 204723, 4601503935811679, 4601219945107113) := by
  decide +kernel

theorem c336 : Small.chkStep 13420710872267 1000000000000 1 (671814 + 2000 + 1) = true := by
  decide +kernel

theorem w337 : walk 13423674649693 673814 204919 204723 4601503935811679 4601219945107113 2000 =
  some (205528, 205329, 4602406415629784, 4602117969775341) := by
  decide +kernel

theorem c337 : Small.chkStep 13423674649693 1000000000000 1 (673814 + 2000 + 1) = true := by
  decide +kernel

theorem w338 : walk 13426629669093 675814 205528 205329 4602406415629784 4602117969775341 2000 =
  some (206155, 205915, 4603332823408621, 4602983786073623) := by
  decide +kernel

theorem c338 : Small.chkStep 13426629669093 1000000000000 1 (675814 + 2000 + 1) = true := by
  decide +kernel

theorem w339 : walk 13429575982075 677814 206155 205915 4603332823408621 4602983786073623 2000 =
  some (206728, 206559, 4604176962800568, 4603932470859378) := by
  decide +kernel

theorem c339 : Small.chkStep 13429575982075 1000000000000 1 (677814 + 2000 + 1) = true := by
  decide +kernel

theorem w340 : walk 13432513639792 679814 206728 206559 4604176962800568 4603932470859378 2000 =
  some (207328, 207178, 4605058232452976, 4604841708231871) := by
  decide +kernel

theorem c340 : Small.chkStep 13432513639792 1000000000000 1 (679814 + 2000 + 1) = true := by
  decide +kernel

theorem w341 : walk 13435442692947 681814 207328 207178 4605058232452976 4604841708231871 2000 =
  some (207955, 207768, 4605976502837139, 4605705766693995) := by
  decide +kernel

theorem c341 : Small.chkStep 13435442692947 1000000000000 1 (681814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
