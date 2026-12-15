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

theorem w836 : walk 14330616011005 1671814 508233 508111 4877603322706007 4877534581505460 2000 =
  some (508848, 508714, 4877970972620883, 4877895045431980) := by
  decide +kernel

theorem c836 : Small.chkStep 14330616011005 1000000000000 1 (1671814 + 2000 + 1) = true := by
  decide +kernel

theorem w837 : walk 14331810172890 1673814 508848 508714 4877970972620883 4877895045431980 2000 =
  some (509436, 509337, 4878322056493389, 4878267025897042) := by
  decide +kernel

theorem c837 : Small.chkStep 14331810172890 1000000000000 1 (1673814 + 2000 + 1) = true := by
  decide +kernel

theorem w838 : walk 14333002910453 1675814 509436 509337 4878322056493389 4878267025897042 2000 =
  some (510042, 509946, 4878683457270628, 4878630213676782) := by
  decide +kernel

theorem c838 : Small.chkStep 14333002910453 1000000000000 1 (1675814 + 2000 + 1) = true := by
  decide +kernel

theorem w839 : walk 14334194227088 1677814 510042 509946 4878683457270628 4878630213676782 2000 =
  some (510651, 510557, 4879046213741041, 4878994160885588) := by
  decide +kernel

theorem c839 : Small.chkStep 14334194227088 1000000000000 1 (1677814 + 2000 + 1) = true := by
  decide +kernel

theorem w840 : walk 14335384126176 1679814 510651 510557 4879046213741041 4878994160885588 2000 =
  some (511277, 511152, 4879418654698360, 4879348154328492) := by
  decide +kernel

theorem c840 : Small.chkStep 14335384126176 1000000000000 1 (1679814 + 2000 + 1) = true := by
  decide +kernel

theorem w841 : walk 14336572611087 1681814 511277 511152 4879418654698360 4879348154328492 2000 =
  some (511902, 511743, 4879790058710070, 4879699349695085) := by
  decide +kernel

theorem c841 : Small.chkStep 14336572611087 1000000000000 1 (1681814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
