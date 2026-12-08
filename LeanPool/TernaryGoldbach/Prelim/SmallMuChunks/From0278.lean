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

theorem w278 : walk 13231782645934 555814 168973 168925 4542882440594064 4542789978654995 2000 =
  some (169580, 169536, 4543972528140801, 4543887339988699) := by
  decide +kernel

theorem c278 : Small.chkStep 13231782645934 1000000000000 1 (555814 + 2000 + 1) = true := by
  decide +kernel

theorem w279 : walk 13235361651750 557814 169580 169536 4543972528140801 4543887339988699 2000 =
  some (170165, 170167, 4545019424719514, 4545016473817168) := by
  decide +kernel

theorem c279 : Small.chkStep 13235361651750 1000000000000 1 (557814 + 2000 + 1) = true := by
  decide +kernel

theorem w280 : walk 13238927893950 559814 170165 170167 4545019424719514 4545016473817168 2000 =
  some (170778, 170765, 4546112398015667, 4546082855165096) := by
  decide +kernel

theorem c280 : Small.chkStep 13238927893950 1000000000000 1 (559814 + 2000 + 1) = true := by
  decide +kernel

theorem w281 : walk 13242481463249 561814 170778 170765 4546112398015667 4546082855165096 2000 =
  some (171394, 171366, 4547206907890815, 4547150697123275) := by
  decide +kernel

theorem c281 : Small.chkStep 13242481463249 1000000000000 1 (561814 + 2000 + 1) = true := by
  decide +kernel

theorem w282 : walk 13246022449394 563814 171394 171366 4547206907890815 4547150697123275 2000 =
  some (171989, 171988, 4548260314749918, 4548251970834441) := by
  decide +kernel

theorem c282 : Small.chkStep 13246022449394 1000000000000 1 (563814 + 2000 + 1) = true := by
  decide +kernel

theorem w283 : walk 13249550941186 565814 171989 171988 4548260314749918 4548251970834441 2000 =
  some (172603, 172590, 4549343596939488, 4549314005115075) := by
  decide +kernel

theorem c283 : Small.chkStep 13249550941186 1000000000000 1 (565814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
