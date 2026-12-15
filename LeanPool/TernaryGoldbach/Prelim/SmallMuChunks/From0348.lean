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

theorem w348 : walk 13455709304396 695814 211604 211404 4611266560523466 4610976768411632 2000 =
  some (212213, 212011, 4612140566674461, 4611847851709598) := by
  decide +kernel

theorem c348 : Small.chkStep 13455709304396 1000000000000 1 (695814 + 2000 + 1) = true := by
  decide +kernel

theorem w349 : walk 13458571294143 697814 212213 212011 4612140566674461 4611847851709598 2000 =
  some (212829, 212617, 4613022065004728, 4612715027736465) := by
  decide +kernel

theorem c349 : Small.chkStep 13458571294143 1000000000000 1 (697814 + 2000 + 1) = true := by
  decide +kernel

theorem w350 : walk 13461425116275 699814 212829 212617 4613022065004728 4612715027736465 2000 =
  some (213434, 213230, 4613885352540008, 4613589712647628) := by
  decide +kernel

theorem c350 : Small.chkStep 13461425116275 1000000000000 1 (699814 + 2000 + 1) = true := by
  decide +kernel

theorem w351 : walk 13464270817277 701814 213434 213230 4613885352540008 4613589712647628 2000 =
  some (214048, 213829, 4614758983597128, 4614441998527514) := by
  decide +kernel

theorem c351 : Small.chkStep 13464270817277 1000000000000 1 (701814 + 2000 + 1) = true := by
  decide +kernel

theorem w352 : walk 13467108443238 703814 214048 213829 4614758983597128 4614441998527514 2000 =
  some (214630, 214459, 4615584722916155, 4615335866860767) := by
  decide +kernel

theorem c352 : Small.chkStep 13467108443238 1000000000000 1 (703814 + 2000 + 1) = true := by
  decide +kernel

theorem w353 : walk 13469938039857 705814 214630 214459 4615584722916155 4615335866860767 2000 =
  some (215226, 215079, 4616427933457389, 4616213059042558) := by
  decide +kernel

theorem c353 : Small.chkStep 13469938039857 1000000000000 1 (705814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
