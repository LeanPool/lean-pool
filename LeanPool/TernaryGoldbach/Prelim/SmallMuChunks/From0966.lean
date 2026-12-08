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

theorem w966 : walk 14475005294570 1931814 587072 587343 4921446577934285 4921572796046313 2000 =
  some (587714, 587922, 4921778738421522, 4921872356606798) := by
  decide +kernel

theorem c966 : Small.chkStep 14475005294570 1000000000000 1 (1931814 + 2000 + 1) = true := by
  decide +kernel

theorem w967 : walk 14476038985221 1933814 587714 587922 4921778738421522 4921872356606798 2000 =
  some (588303, 588543, 4922083161586990, 4922193316940741) := by
  decide +kernel

theorem c967 : Small.chkStep 14476038985221 1000000000000 1 (1933814 + 2000 + 1) = true := by
  decide +kernel

theorem w968 : walk 14477071608460 1935814 588303 588543 4922083161586990 4922193316940741 2000 =
  some (588913, 589154, 4922398111280698, 4922508783187811) := by
  decide +kernel

theorem c968 : Small.chkStep 14477071608460 1000000000000 1 (1935814 + 2000 + 1) = true := by
  decide +kernel

theorem w969 : walk 14478103166487 1937814 588913 589154 4922398111280698 4922508783187811 2000 =
  some (589534, 589744, 4922718408991918, 4922813093577449) := by
  decide +kernel

theorem c969 : Small.chkStep 14478103166487 1000000000000 1 (1937814 + 2000 + 1) = true := by
  decide +kernel

theorem w970 : walk 14479133661500 1939814 589534 589744 4922718408991918 4922813093577449 2000 =
  some (590144, 590348, 4923032706729738, 4923124305994154) := by
  decide +kernel

theorem c970 : Small.chkStep 14479133661500 1000000000000 1 (1939814 + 2000 + 1) = true := by
  decide +kernel

theorem w971 : walk 14480163095685 1941814 590144 590348 4923032706729738 4923124305994154 2000 =
  some (590761, 590947, 4923350287052841, 4923432621063342) := by
  decide +kernel

theorem c971 : Small.chkStep 14480163095685 1000000000000 1 (1941814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
