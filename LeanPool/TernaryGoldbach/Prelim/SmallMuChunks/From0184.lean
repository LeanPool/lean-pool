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

theorem w184 : walk 12820758160373 367814 111742 111871 4417171007810993 4417536398080946 2000 =
  some (112371, 112454, 4418876381514047, 4419117191482343) := by
  decide +kernel

theorem c184 : Small.chkStep 12820758160373 1000000000000 1 (367814 + 2000 + 1) = true := by
  decide +kernel

theorem w185 : walk 12826151698528 369814 112371 112454 4418876381514047 4419117191482343 2000 =
  some (113026, 113018, 4420642660486139, 4420638281267327) := by
  decide +kernel

theorem c185 : Small.chkStep 12826151698528 1000000000000 1 (369814 + 2000 + 1) = true := by
  decide +kernel

theorem w186 : walk 12831516302418 371814 113026 113018 4420642660486139 4420638281267327 2000 =
  some (113633, 113624, 4422270799782862, 4422263752997995) := by
  decide +kernel

theorem c186 : Small.chkStep 12831516302418 1000000000000 1 (371814 + 2000 + 1) = true := by
  decide +kernel

theorem w187 : walk 12836852280830 373814 113633 113624 4422270799782862 4422263752997995 2000 =
  some (114235, 114232, 4423876999739887, 4423885809954206) := by
  decide +kernel

theorem c187 : Small.chkStep 12836852280830 1000000000000 1 (373814 + 2000 + 1) = true := by
  decide +kernel

theorem w188 : walk 12842159937633 375814 114235 114232 4423876999739887 4423885809954206 2000 =
  some (114845, 114836, 4425495791978850, 4425488794942297) := by
  decide +kernel

theorem c188 : Small.chkStep 12842159937633 1000000000000 1 (375814 + 2000 + 1) = true := by
  decide +kernel

theorem w189 : walk 12847439571885 377814 114845 114836 4425495791978850 4425488794942297 2000 =
  some (115462, 115436, 4427124560675861, 4427072700459511) := by
  decide +kernel

theorem c189 : Small.chkStep 12847439571885 1000000000000 1 (377814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
