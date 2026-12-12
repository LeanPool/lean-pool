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

theorem w354 : walk 13472759652446 707814 215226 215079 4616427933457389 4616213059042558 2000 =
  some (215837, 215685, 4617289970269063, 4617067979203212) := by
  decide +kernel

theorem c354 : Small.chkStep 13472759652446 1000000000000 1 (707814 + 2000 + 1) = true := by
  decide +kernel

theorem w355 : walk 13475573325933 709814 215837 215685 4617289970269063 4617067979203212 2000 =
  some (216437, 216301, 4618134101564613, 4617934559289344) := by
  decide +kernel

theorem c355 : Small.chkStep 13475573325933 1000000000000 1 (709814 + 2000 + 1) = true := by
  decide +kernel

theorem w356 : walk 13478379104868 711814 216437 216301 4618134101564613 4617934559289344 2000 =
  some (217019, 216935, 4618950578633919, 4618824002562495) := by
  decide +kernel

theorem c356 : Small.chkStep 13478379104868 1000000000000 1 (711814 + 2000 + 1) = true := by
  decide +kernel

theorem w357 : walk 13481177033430 713814 217019 216935 4618950578633919 4618824002562495 2000 =
  some (217645, 217530, 4619826340664272, 4619656368622400) := by
  decide +kernel

theorem c357 : Small.chkStep 13481177033430 1000000000000 1 (713814 + 2000 + 1) = true := by
  decide +kernel

theorem w358 : walk 13483967155424 715814 217645 217530 4619826340664272 4619656368622400 2000 =
  some (218266, 218122, 4620692652084947, 4620482258094883) := by
  decide +kernel

theorem c358 : Small.chkStep 13483967155424 1000000000000 1 (715814 + 2000 + 1) = true := by
  decide +kernel

theorem w359 : walk 13486749514293 717814 218266 218122 4620692652084947 4620482258094883 2000 =
  some (218880, 218728, 4621546869824348, 4621325277207602) := by
  decide +kernel

theorem c359 : Small.chkStep 13486749514293 1000000000000 1 (717814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
