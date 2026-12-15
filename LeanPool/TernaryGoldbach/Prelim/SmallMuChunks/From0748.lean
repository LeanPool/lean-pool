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

theorem w748 : walk 14219517938255 1495814 454505 454847 4843641352751327 4843873486281607 2000 =
  some (455100, 455460, 4844038855229074, 4844283029903375) := by
  decide +kernel

theorem c748 : Small.chkStep 14219517938255 1000000000000 1 (1495814 + 2000 + 1) = true := by
  decide +kernel

theorem w749 : walk 14220852325953 1497814 455100 455460 4844038855229074 4844283029903375 2000 =
  some (455738, 456041, 4844464530638421, 4844670665677518) := by
  decide +kernel

theorem c749 : Small.chkStep 14220852325953 1000000000000 1 (1497814 + 2000 + 1) = true := by
  decide +kernel

theorem w750 : walk 14222184935432 1499814 455738 456041 4844464530638421 4844670665677518 2000 =
  some (456326, 456671, 4844856316166810, 4845090438841909) := by
  decide +kernel

theorem c750 : Small.chkStep 14222184935432 1000000000000 1 (1499814 + 2000 + 1) = true := by
  decide +kernel

theorem w751 : walk 14223515771427 1501814 456326 456671 4844856316166810 4845090438841909 2000 =
  some (456962, 457252, 4845279521165101, 4845477045546167) := by
  decide +kernel

theorem c751 : Small.chkStep 14223515771427 1000000000000 1 (1501814 + 2000 + 1) = true := by
  decide +kernel

theorem w752 : walk 14224844838650 1503814 456962 457252 4845279521165101 4845477045546167 2000 =
  some (457562, 457865, 4845678246494215, 4845884398178730) := by
  decide +kernel

theorem c752 : Small.chkStep 14224844838650 1000000000000 1 (1503814 + 2000 + 1) = true := by
  decide +kernel

theorem w753 : walk 14226172141799 1505814 457562 457865 4845678246494215 4845884398178730 2000 =
  some (458166, 458478, 4846079092905635, 4846291215751467) := by
  decide +kernel

theorem c753 : Small.chkStep 14226172141799 1000000000000 1 (1505814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
