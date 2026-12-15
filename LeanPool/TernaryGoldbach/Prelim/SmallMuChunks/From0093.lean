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

theorem w93 : walk 12143212715474 185814 56498 56471 4209886634684339 4209721228698341 2000 = some
  (57100, 57077, 4213109374267018, 4212964898303258) := by
  decide +kernel

theorem c93 : Small.chkStep 12143212715474 1000000000000 1 (185814 + 2000 + 1) = true := by
  decide +kernel

theorem w94 : walk 12153805193296 187814 57100 57077 4213109374267018 4212964898303258 2000 = some
  (57713, 57682, 4216356364640115, 4216168697084397) := by
  decide +kernel

theorem c94 : Small.chkStep 12153805193296 1000000000000 1 (187814 + 2000 + 1) = true := by
  decide +kernel

theorem w95 : walk 12164286645541 189814 57713 57682 4216356364640115 4216168697084397 2000 = some
  (58349, 58260, 4219689456985087, 4219197840599881) := by
  decide +kernel

theorem c95 : Small.chkStep 12164286645541 1000000000000 1 (189814 + 2000 + 1) = true := by
  decide +kernel

theorem w96 : walk 12174659375527 191814 58349 58260 4219689456985087 4219197840599881 2000 = some
  (58922, 58902, 4222661074859537, 4222527711905663) := by
  decide +kernel

theorem c96 : Small.chkStep 12174659375527 1000000000000 1 (191814 + 2000 + 1) = true := by
  decide +kernel

theorem w97 : walk 12184925615631 193814 58922 58902 4222661074859537 4222527711905663 2000 = some
  (59516, 59523, 4225710023606995, 4225715383394889) := by
  decide +kernel

theorem c97 : Small.chkStep 12184925615631 1000000000000 1 (193814 + 2000 + 1) = true := by
  decide +kernel

theorem w98 : walk 12195087530174 195814 59516 59523 4225710023606995 4225715383394889 2000 = some
  (60125, 60126, 4228804420970557, 4228779031124223) := by
  decide +kernel

theorem c98 : Small.chkStep 12195087530174 1000000000000 1 (195814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
