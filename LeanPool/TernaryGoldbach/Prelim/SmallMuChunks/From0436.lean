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

theorem w436 : walk 13680623962524 871814 264965 265035 4679623216567259 4679699593730195 2000 =
  some (265565, 265650, 4680310631185986, 4680404225127408) := by
  decide +kernel

theorem c436 : Small.chkStep 13680623962524 1000000000000 1 (871814 + 2000 + 1) = true := by
  decide +kernel

theorem w437 : walk 13682910161173 873814 265565 265650 4680310631185986 4680404225127408 2000 =
  some (266154, 266274, 4680983937267047, 4681117503952237) := by
  decide +kernel

theorem c437 : Small.chkStep 13682910161173 1000000000000 1 (873814 + 2000 + 1) = true := by
  decide +kernel

theorem w438 : walk 13685191145038 875814 266154 266274 4680983937267047 4681117503952237 2000 =
  some (266746, 266899, 4681659089843921, 4681830331905184) := by
  decide +kernel

theorem c438 : Small.chkStep 13685191145038 1000000000000 1 (875814 + 2000 + 1) = true := by
  decide +kernel

theorem w439 : walk 13687466937854 877814 266746 266899 4681659089843921 4681830331905184 2000 =
  some (267362, 267496, 4682360015892126, 4682509677826485) := by
  decide +kernel

theorem c439 : Small.chkStep 13687466937854 1000000000000 1 (877814 + 2000 + 1) = true := by
  decide +kernel

theorem w440 : walk 13689737563195 879814 267362 267496 4682360015892126 4682509677826485 2000 =
  some (267961, 268116, 4683040040432800, 4683213597713332) := by
  decide +kernel

theorem c440 : Small.chkStep 13689737563195 1000000000000 1 (879814 + 2000 + 1) = true := by
  decide +kernel

theorem w441 : walk 13692003044475 881814 267961 268116 4683040040432800 4683213597713332 2000 =
  some (268577, 268718, 4683737831607765, 4683895476753534) := by
  decide +kernel

theorem c441 : Small.chkStep 13692003044475 1000000000000 1 (881814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
