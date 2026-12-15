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

theorem w1024 : walk 14533260103960 2047814 622346 622604 4939178731692086 4939298670716180 2000 =
  some (622951, 623214, 4939474023485637, 4939596403595839) := by
  decide +kernel

theorem c1024 : Small.chkStep 14533260103960 1000000000000 1 (2047814 + 2000 + 1) = true := by
  decide +kernel

theorem w1025 : walk 14534235326083 2049814 622951 623214 4939474023485637 4939596403595839 2000 =
  some (623543, 623831, 4939762690061101, 4939897259064574) := by
  decide +kernel

theorem c1025 : Small.chkStep 14534235326083 1000000000000 1 (2049814 + 2000 + 1) = true := by
  decide +kernel

theorem w1026 : walk 14535209598075 2051814 623543 623831 4939762690061101 4939897259064574 2000 =
  some (624145, 624442, 4940055948437775, 4940194897604144) := by
  decide +kernel

theorem c1026 : Small.chkStep 14535209598075 1000000000000 1 (2051814 + 2000 + 1) = true := by
  decide +kernel

theorem w1027 : walk 14536182921784 2053814 624145 624442 4940055948437775 4940194897604144 2000 =
  some (624753, 625048, 4940351838547914, 4940489815342180) := by
  decide +kernel

theorem c1027 : Small.chkStep 14536182921784 1000000000000 1 (2053814 + 2000 + 1) = true := by
  decide +kernel

theorem w1028 : walk 14537155299056 2055814 624753 625048 4940351838547914 4940489815342180 2000 =
  some (625363, 625655, 4940648414806929, 4940784930548460) := by
  decide +kernel

theorem c1028 : Small.chkStep 14537155299056 1000000000000 1 (2055814 + 2000 + 1) = true := by
  decide +kernel

theorem w1029 : walk 14538126731728 2057814 625363 625655 4940648414806929 4940784930548460 2000 =
  some (625989, 626245, 4940952475823595, 4941071500905698) := by
  decide +kernel

theorem c1029 : Small.chkStep 14538126731728 1000000000000 1 (2057814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
