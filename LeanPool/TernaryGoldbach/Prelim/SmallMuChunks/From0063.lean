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

theorem w63 : walk 11758339185612 125814 38244 38247 4091285493542891 4091262043194954 2000 = some
  (38893, 38815, 4096402916585461, 4095741419135065) := by
  decide +kernel

theorem c63 : Small.chkStep 11758339185612 1000000000000 1 (125814 + 2000 + 1) = true := by
  decide +kernel

theorem w64 : walk 11773865639670 127814 38893 38815 4096402916585461 4095741419135065 2000 = some
  (39460, 39465, 4100805152164530, 4100787066417645) := by
  decide +kernel

theorem c64 : Small.chkStep 11773865639670 1000000000000 1 (127814 + 2000 + 1) = true := by
  decide +kernel

theorem w65 : walk 11789154704079 129814 39460 39465 4100805152164530 4100787066417645 2000 = some
  (40066, 40072, 4105437661679205, 4105427566627730) := by
  decide +kernel

theorem c65 : Small.chkStep 11789154704079 1000000000000 1 (129814 + 2000 + 1) = true := by
  decide +kernel

theorem w66 : walk 11804213528733 131814 40066 40072 4105437661679205 4105427566627730 2000 = some
  (40658, 40694, 4109894888970105, 4110111047189966) := by
  decide +kernel

theorem c66 : Small.chkStep 11804213528733 1000000000000 1 (131814 + 2000 + 1) = true := by
  decide +kernel

theorem w67 : walk 11819048945294 133814 40658 40694 4109894888970105 4110111047189966 2000 = some
  (41280, 41286, 4114509506239582, 4114501518021070) := by
  decide +kernel

theorem c67 : Small.chkStep 11819048945294 1000000000000 1 (133814 + 2000 + 1) = true := by
  decide +kernel

theorem w68 : walk 11833667485802 135814 41280 41286 4114509506239582 4114501518021070 2000 = some
  (41854, 41931, 4118704844344776, 4119216224648124) := by
  decide +kernel

theorem c68 : Small.chkStep 11833667485802 1000000000000 1 (135814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
