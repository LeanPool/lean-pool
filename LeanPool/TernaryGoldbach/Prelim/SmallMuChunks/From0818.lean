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

theorem w818 : walk 14308873595223 1635814 497272 497198 4870974942105255 4870936071704987 2000 =
  some (497867, 497813, 4871338448485073, 4871311806175683) := by
  decide +kernel

theorem c818 : Small.chkStep 14308873595223 1000000000000 1 (1635814 + 2000 + 1) = true := by
  decide +kernel

theorem w819 : walk 14310093989379 1637814 497867 497813 4871338448485073 4871311806175683 2000 =
  some (498519, 498376, 4871736292931490, 4871655351844543) := by
  decide +kernel

theorem c819 : Small.chkStep 14310093989379 1000000000000 1 (1637814 + 2000 + 1) = true := by
  decide +kernel

theorem w820 : walk 14311312895988 1639814 498519 498376 4871736292931490 4871655351844543 2000 =
  some (499135, 498977, 4872111718489850, 4872021631898812) := by
  decide +kernel

theorem c820 : Small.chkStep 14311312895988 1000000000000 1 (1639814 + 2000 + 1) = true := by
  decide +kernel

theorem w821 : walk 14312530318672 1641814 499135 498977 4872111718489850 4872021631898812 2000 =
  some (499743, 499585, 4872481819357519, 4872391724901898) := by
  decide +kernel

theorem c821 : Small.chkStep 14312530318672 1000000000000 1 (1641814 + 2000 + 1) = true := by
  decide +kernel

theorem w822 : walk 14313746261040 1643814 499743 499585 4872481819357519 4872391724901898 2000 =
  some (500372, 500170, 4872864233550315, 4872747388987563) := by
  decide +kernel

theorem c822 : Small.chkStep 14313746261040 1000000000000 1 (1643814 + 2000 + 1) = true := by
  decide +kernel

theorem w823 : walk 14314960726688 1645814 500372 500170 4872864233550315 4872747388987563 2000 =
  some (500987, 500767, 4873237674039634, 4873109912535991) := by
  decide +kernel

theorem c823 : Small.chkStep 14314960726688 1000000000000 1 (1645814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
