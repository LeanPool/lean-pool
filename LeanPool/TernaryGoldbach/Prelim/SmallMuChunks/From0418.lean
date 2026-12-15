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

theorem w418 : walk 13638552592136 835814 253977 254145 4666752790081529 4666942573283574 2000 =
  some (254590, 254740, 4667485307713817, 4667653624288600) := by
  decide +kernel

theorem c418 : Small.chkStep 13638552592136 1000000000000 1 (835814 + 2000 + 1) = true := by
  decide +kernel

theorem w419 : walk 13640936909235 837814 254590 254740 4667485307713817 4667653624288600 2000 =
  some (255197, 255349, 4668208960915040, 4668379640100430) := by
  decide +kernel

theorem c419 : Small.chkStep 13640936909235 1000000000000 1 (837814 + 2000 + 1) = true := by
  decide +kernel

theorem w420 : walk 13643315554886 839814 255197 255349 4668208960915040 4668379640100430 2000 =
  some (255807, 255959, 4668934436625342, 4669105135129509) := by
  decide +kernel

theorem c420 : Small.chkStep 13643315554886 1000000000000 1 (839814 + 2000 + 1) = true := by
  decide +kernel

theorem w421 : walk 13645688556006 841814 255807 255959 4668934436625342 4669105135129509 2000 =
  some (256379, 256598, 4669613114369238, 4669863309878683) := by
  decide +kernel

theorem c421 : Small.chkStep 13645688556006 1000000000000 1 (841814 + 2000 + 1) = true := by
  decide +kernel

theorem w422 : walk 13648055939320 843814 256379 256598 4669613114369238 4669863309878683 2000 =
  some (256986, 257204, 4670331582932390, 4670580657736413) := by
  decide +kernel

theorem c422 : Small.chkStep 13648055939320 1000000000000 1 (843814 + 2000 + 1) = true := by
  decide +kernel

theorem w423 : walk 13650417731364 845814 256986 257204 4670331582932390 4670580657736413 2000 =
  some (257625, 257777, 4671086182626049, 4671257299340561) := by
  decide +kernel

theorem c423 : Small.chkStep 13650417731364 1000000000000 1 (845814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
