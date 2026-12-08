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

theorem w824 : walk 14316173719198 1647814 500987 500767 4873237674039634 4873109912535991 2000 =
  some (501580, 501393, 4873597329762398, 4873489575357514) := by
  decide +kernel

theorem c824 : Small.chkStep 14316173719198 1000000000000 1 (1647814 + 2000 + 1) = true := by
  decide +kernel

theorem w825 : walk 14317385242140 1649814 501580 501393 4873597329762398 4873489575357514 2000 =
  some (502204, 501985, 4873975323701075, 4873848187184904) := by
  decide +kernel

theorem c825 : Small.chkStep 14317385242140 1000000000000 1 (1649814 + 2000 + 1) = true := by
  decide +kernel

theorem w826 : walk 14318595299069 1651814 502204 501985 4873975323701075 4873848187184904 2000 =
  some (502830, 502582, 4874354069840943, 4874209391227825) := by
  decide +kernel

theorem c826 : Small.chkStep 14318595299069 1000000000000 1 (1651814 + 2000 + 1) = true := by
  decide +kernel

theorem w827 : walk 14319803893531 1653814 502830 502582 4874354069840943 4874209391227825 2000 =
  some (503407, 503218, 4874702749311008, 4874593724289889) := by
  decide +kernel

theorem c827 : Small.chkStep 14319803893531 1000000000000 1 (1653814 + 2000 + 1) = true := by
  decide +kernel

theorem w828 : walk 14321011029054 1655814 503407 503218 4874702749311008 4874593724289889 2000 =
  some (503997, 503848, 4875058849649396, 4874973974380365) := by
  decide +kernel

theorem c828 : Small.chkStep 14321011029054 1000000000000 1 (1655814 + 2000 + 1) = true := by
  decide +kernel

theorem w829 : walk 14322216709159 1657814 503997 503848 4875058849649396 4874973974380365 2000 =
  some (504596, 504460, 4875419951712665, 4875342910486361) := by
  decide +kernel

theorem c829 : Small.chkStep 14322216709159 1000000000000 1 (1657814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
