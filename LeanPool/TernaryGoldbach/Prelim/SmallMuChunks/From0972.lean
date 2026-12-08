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

theorem w972 : walk 14481191471225 1943814 590761 590947 4923350287052841 4923432621063342 2000 =
  some (591371, 591560, 4923663946828649, 4923747813188650) := by
  decide +kernel

theorem c972 : Small.chkStep 14481191471225 1000000000000 1 (1943814 + 2000 + 1) = true := by
  decide +kernel

theorem w973 : walk 14482218790295 1945814 591371 591560 4923663946828649 4923747813188650 2000 =
  some (591942, 592202, 4923957250106175, 4924077578614777) := by
  decide +kernel

theorem c973 : Small.chkStep 14482218790295 1000000000000 1 (1945814 + 2000 + 1) = true := by
  decide +kernel

theorem w974 : walk 14483245055064 1947814 591942 592202 4923957250106175 4924077578614777 2000 =
  some (592565, 592793, 4924276928661841, 4924380843600005) := by
  decide +kernel

theorem c974 : Small.chkStep 14483245055064 1000000000000 1 (1947814 + 2000 + 1) = true := by
  decide +kernel

theorem w975 : walk 14484270267693 1949814 592565 592793 4924276928661841 4924380843600005 2000 =
  some (593171, 593406, 4924587565341532, 4924695073825400) := by
  decide +kernel

theorem c975 : Small.chkStep 14484270267693 1000000000000 1 (1949814 + 2000 + 1) = true := by
  decide +kernel

theorem w976 : walk 14485294430338 1951814 593171 593406 4924587565341532 4924695073825400 2000 =
  some (593770, 594021, 4924894306219175, 4925009999654503) := by
  decide +kernel

theorem c976 : Small.chkStep 14485294430338 1000000000000 1 (1951814 + 2000 + 1) = true := by
  decide +kernel

theorem w977 : walk 14486317545147 1953814 593770 594021 4924894306219175 4925009999654503 2000 =
  some (594360, 594649, 4925196123971246, 4925331259537807) := by
  decide +kernel

theorem c977 : Small.chkStep 14486317545147 1000000000000 1 (1953814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
