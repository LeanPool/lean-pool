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

theorem w900 : walk 14404305048993 1799814 547286 546876 4900112152478236 4899876900010600 2000 =
  some (547908, 547466, 4900457547261912, 4900204534245595) := by
  decide +kernel

theorem c900 : Small.chkStep 14404305048993 1000000000000 1 (1799814 + 2000 + 1) = true := by
  decide +kernel

theorem w901 : walk 14405414425277 1801814 547908 547466 4900457547261912 4900204534245595 2000 =
  some (548495, 548095, 4900783152072088, 4900553431521708) := by
  decide +kernel

theorem c901 : Small.chkStep 14405414425277 1000000000000 1 (1801814 + 2000 + 1) = true := by
  decide +kernel

theorem w902 : walk 14406522572208 1803814 548495 548095 4900783152072088 4900553431521708 2000 =
  some (549091, 548713, 4901113387183713, 4900895842001986) := by
  decide +kernel

theorem c902 : Small.chkStep 14406522572208 1000000000000 1 (1803814 + 2000 + 1) = true := by
  decide +kernel

theorem w903 : walk 14407629492510 1805814 549091 548713 4901113387183713 4900895842001986 2000 =
  some (549696, 549326, 4901448230610196, 4901235112463625) := by
  decide +kernel

theorem c903 : Small.chkStep 14407629492510 1000000000000 1 (1805814 + 2000 + 1) = true := by
  decide +kernel

theorem w904 : walk 14408735188893 1807814 549696 549326 4901448230610196 4901235112463625 2000 =
  some (550320, 549920, 4901793206384528, 4901563505529444) := by
  decide +kernel

theorem c904 : Small.chkStep 14408735188893 1000000000000 1 (1807814 + 2000 + 1) = true := by
  decide +kernel

theorem w905 : walk 14409839664062 1809814 550320 549920 4901793206384528 4901563505529444 2000 =
  some (550917, 550540, 4902122886015719, 4901905898344528) := by
  decide +kernel

theorem c905 : Small.chkStep 14409839664062 1000000000000 1 (1809814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
