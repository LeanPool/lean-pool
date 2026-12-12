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

theorem w990 : walk 14499523650275 1979814 601704 601894 4928928205169877 4929013074797425 2000 =
  some (602313, 602499, 4929235652778342, 4929318506151339) := by
  decide +kernel

theorem c990 : Small.chkStep 14499523650275 1000000000000 1 (1979814 + 2000 + 1) = true := by
  decide +kernel

theorem w991 : walk 14500532317331 1981814 602313 602499 4929235652778342 4929318506151339 2000 =
  some (602900, 603132, 4929531696893284, 4929637750299230) := by
  decide +kernel

theorem c991 : Small.chkStep 14500532317331 1000000000000 1 (1981814 + 2000 + 1) = true := by
  decide +kernel

theorem w992 : walk 14501539968004 1983814 602900 603132 4929531696893284 4929637750299230 2000 =
  some (603474, 603774, 4929820893292803, 4929961204923713) := by
  decide +kernel

theorem c992 : Small.chkStep 14501539968004 1000000000000 1 (1983814 + 2000 + 1) = true := by
  decide +kernel

theorem w993 : walk 14502546604338 1985814 603474 603774 4929820893292803 4929961204923713 2000 =
  some (604083, 604378, 4930127417252322, 4930265205353313) := by
  decide +kernel

theorem c993 : Small.chkStep 14502546604338 1000000000000 1 (1985814 + 2000 + 1) = true := by
  decide +kernel

theorem w994 : walk 14503552228375 1987814 604083 604378 4930127417252322 4930265205353313 2000 =
  some (604705, 604973, 4930440162708540, 4930564381775627) := by
  decide +kernel

theorem c994 : Small.chkStep 14503552228375 1000000000000 1 (1987814 + 2000 + 1) = true := by
  decide +kernel

theorem w995 : walk 14504556842148 1989814 604705 604973 4930440162708540 4930564381775627 2000 =
  some (605316, 605578, 4930747073939945, 4930868275336888) := by
  decide +kernel

theorem c995 : Small.chkStep 14504556842148 1000000000000 1 (1989814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
