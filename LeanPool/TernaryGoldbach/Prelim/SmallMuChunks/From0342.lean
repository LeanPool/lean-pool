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

theorem w342 : walk 13438363191799 683814 207955 207768 4605976502837139 4605705766693995 2000 =
  some (208560, 208379, 4606859946257126, 4606597986849116) := by
  decide +kernel

theorem c342 : Small.chkStep 13438363191799 1000000000000 1 (683814 + 2000 + 1) = true := by
  decide +kernel

theorem w343 : walk 13441275186169 685814 208560 208379 4606859946257126 4606597986849116 2000 =
  some (209167, 208986, 4607743738933716, 4607481775262101) := by
  decide +kernel

theorem c343 : Small.chkStep 13441275186169 1000000000000 1 (685814 + 2000 + 1) = true := by
  decide +kernel

theorem w344 : walk 13444178725443 687814 209167 208986 4607743738933716 4607481775262101 2000 =
  some (209778, 209587, 4608630761479895, 4608354290376102) := by
  decide +kernel

theorem c344 : Small.chkStep 13444178725443 1000000000000 1 (687814 + 2000 + 1) = true := by
  decide +kernel

theorem w345 : walk 13447073858579 689814 209778 209587 4608630761479895 4608354290376102 2000 =
  some (210394, 210182, 4609522484674760, 4609215575228100) := by
  decide +kernel

theorem c345 : Small.chkStep 13447073858579 1000000000000 1 (689814 + 2000 + 1) = true := by
  decide +kernel

theorem w346 : walk 13449960634109 691814 210394 210182 4609522484674760 4609215575228100 2000 =
  some (211007, 210784, 4610407306682755, 4610084472468263) := by
  decide +kernel

theorem c346 : Small.chkStep 13449960634109 1000000000000 1 (691814 + 2000 + 1) = true := by
  decide +kernel

theorem w347 : walk 13452839100148 693814 211007 210784 4610407306682755 4610084472468263 2000 =
  some (211604, 211404, 4611266560523466, 4610976768411632) := by
  decide +kernel

theorem c347 : Small.chkStep 13452839100148 1000000000000 1 (693814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
