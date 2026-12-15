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

theorem w236 : walk 13068572229895 471814 143464 143369 4493142758416755 4492924973888753 2000 =
  some (144065, 143981, 4494413920715484, 4494219305566350) := by
  decide +kernel

theorem c236 : Small.chkStep 13068572229895 1000000000000 1 (471814 + 2000 + 1) = true := by
  decide +kernel

theorem w237 : walk 13072784402966 473814 144065 143981 4494413920715484 4494219305566350 2000 =
  some (144647, 144607, 4495639695550167, 4495537687407399) := by
  decide +kernel

theorem c237 : Small.chkStep 13072784402966 1000000000000 1 (473814 + 2000 + 1) = true := by
  decide +kernel

theorem w238 : walk 13076978908031 475814 144647 144607 4495639695550167 4495537687407399 2000 =
  some (145262, 145214, 4496929510772659, 4496810727145999) := by
  decide +kernel

theorem c238 : Small.chkStep 13076978908031 1000000000000 1 (475814 + 2000 + 1) = true := by
  decide +kernel

theorem w239 : walk 13081155892686 477814 145262 145214 4496929510772659 4496810727145999 2000 =
  some (145869, 145821, 4498197141650578, 4498078549341342) := by
  decide +kernel

theorem c239 : Small.chkStep 13081155892686 1000000000000 1 (477814 + 2000 + 1) = true := by
  decide +kernel

theorem w240 : walk 13085315502690 479814 145869 145821 4498197141650578 4498078549341342 2000 =
  some (146462, 146447, 4499430413211531, 4499380540406842) := by
  decide +kernel

theorem c240 : Small.chkStep 13085315502690 1000000000000 1 (479814 + 2000 + 1) = true := by
  decide +kernel

theorem w241 : walk 13089457881986 481814 146462 146447 4499430413211531 4499380540406842 2000 =
  some (147067, 147053, 4500683447935482, 4500635709368527) := by
  decide +kernel

theorem c241 : Small.chkStep 13089457881986 1000000000000 1 (481814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
