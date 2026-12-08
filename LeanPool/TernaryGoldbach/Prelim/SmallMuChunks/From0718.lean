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

theorem w718 : walk 14178635158902 1435814 436406 436467 4831290774699313 4831334114359055 2000 =
  some (437012, 437077, 4831712539821413, 4831758665128483) := by
  decide +kernel

theorem c718 : Small.chkStep 14178635158902 1000000000000 1 (1435814 + 2000 + 1) = true := by
  decide +kernel

theorem w719 : walk 14180025191896 1437814 437012 437077 4831712539821413 4831758665128483 2000 =
  some (437599, 437709, 4832120517600431, 4832197913372441) := by
  decide +kernel

theorem c719 : Small.chkStep 14180025191896 1000000000000 1 (1437814 + 2000 + 1) = true := by
  decide +kernel

theorem w720 : walk 14181413295380 1439814 437599 437709 4832120517600431 4832197913372441 2000 =
  some (438219, 438309, 4832550829670781, 4832614344712404) := by
  decide +kernel

theorem c720 : Small.chkStep 14181413295380 1000000000000 1 (1439814 + 2000 + 1) = true := by
  decide +kernel

theorem w721 : walk 14182799474703 1441814 438219 438309 4832550829670781 4832614344712404 2000 =
  some (438838, 438903, 4832979859324146, 4833026031740327) := by
  decide +kernel

theorem c721 : Small.chkStep 14182799474703 1000000000000 1 (1441814 + 2000 + 1) = true := by
  decide +kernel

theorem w722 : walk 14184183735193 1443814 438838 438903 4832979859324146 4833026031740327 2000 =
  some (439442, 439513, 4833397905663334, 4833448230926239) := by
  decide +kernel

theorem c722 : Small.chkStep 14184183735193 1000000000000 1 (1443814 + 2000 + 1) = true := by
  decide +kernel

theorem w723 : walk 14185566082154 1445814 439442 439513 4833397905663334 4833448230926239 2000 =
  some (440062, 440107, 4833826436885312, 4833858784505329) := by
  decide +kernel

theorem c723 : Small.chkStep 14185566082154 1000000000000 1 (1445814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
