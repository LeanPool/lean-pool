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

theorem w1048 : walk 14556406885653 2095814 636874 637233 4946191248316541 4946359938916379 2000 =
  some (637481, 637842, 4946480735157042, 4946650378879776) := by
  decide +kernel

theorem c1048 : Small.chkStep 14556406885653 1000000000000 1 (2095814 + 2000 + 1) = true := by
  decide +kernel

theorem w1049 : walk 14557359804396 2097814 637481 637842 4946480735157042 4946650378879776 2000 =
  some (638085, 638456, 4946768517998724, 4946942922756272) := by
  decide +kernel

theorem c1049 : Small.chkStep 14557359804396 1000000000000 1 (2097814 + 2000 + 1) = true := by
  decide +kernel

theorem w1050 : walk 14558311815949 2099814 638085 638456 4946768517998724 4946942922756272 2000 =
  some (638681, 639077, 4947052218109097, 4947238521144468) := by
  decide +kernel

theorem c1050 : Small.chkStep 14558311815949 1000000000000 1 (2099814 + 2000 + 1) = true := by
  decide +kernel

theorem w1051 : walk 14559262922038 2101814 638681 639077 4947052218109097 4947238521144468 2000 =
  some (639276, 639705, 4947335173246533, 4947537166914509) := by
  decide +kernel

theorem c1051 : Small.chkStep 14559262922038 1000000000000 1 (2101814 + 2000 + 1) = true := by
  decide +kernel

theorem w1052 : walk 14560213124384 2103814 639276 639705 4947335173246533 4947537166914509 2000 =
  some (639870, 640326, 4947617384478220, 4947832203551221) := by
  decide +kernel

theorem c1052 : Small.chkStep 14560213124384 1000000000000 1 (2103814 + 2000 + 1) = true := by
  decide +kernel

theorem w1053 : walk 14561162424702 2105814 639870 640326 4947617384478220 4947832203551221 2000 =
  some (640488, 640923, 4947910717928276, 4948115569349381) := by
  decide +kernel

theorem c1053 : Small.chkStep 14561162424702 1000000000000 1 (2105814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
