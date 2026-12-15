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

theorem w154 : walk 12643730624836 307814 93655 93484 4363517257597793 4362934059661458 2000 = some
  (94250, 94101, 4365444107023818, 4364931933671834) := by
  decide +kernel

theorem c154 : Small.chkStep 12643730624836 1000000000000 1 (307814 + 2000 + 1) = true := by
  decide +kernel

theorem w155 : walk 12650165342919 309814 94250 94101 4365444107023818 4364931933671834 2000 = some
  (94858, 94711, 4367400262501984, 4366894516014192) := by
  decide +kernel

theorem c155 : Small.chkStep 12650165342919 1000000000000 1 (309814 + 2000 + 1) = true := by
  decide +kernel

theorem w156 : walk 12656558919996 311814 94858 94711 4367400262501984 4366894516014192 2000 = some
  (95450, 95338, 4369292795095574, 4368898864763820) := by
  decide +kernel

theorem c156 : Small.chkStep 12656558919996 1000000000000 1 (311814 + 2000 + 1) = true := by
  decide +kernel

theorem w157 : walk 12662911878803 313814 95450 95338 4369292795095574 4368898864763820 2000 = some
  (96068, 95937, 4371255880081981, 4370801505136109) := by
  decide +kernel

theorem c157 : Small.chkStep 12662911878803 1000000000000 1 (313814 + 2000 + 1) = true := by
  decide +kernel

theorem w158 : walk 12669224732179 315814 96068 95937 4371255880081981 4370801505136109 2000 = some
  (96656, 96564, 4373111904961374, 4372780502494272) := by
  decide +kernel

theorem c158 : Small.chkStep 12669224732179 1000000000000 1 (315814 + 2000 + 1) = true := by
  decide +kernel

theorem w159 : walk 12675497983310 317814 96656 96564 4373111904961374 4372780502494272 2000 = some
  (97259, 97177, 4375003267499575, 4374703259767210) := by
  decide +kernel

theorem c159 : Small.chkStep 12675497983310 1000000000000 1 (317814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
