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

theorem w148 : walk 12604227768044 295814 90002 89838 4351411513999744 4350853345932131 2000 = some
  (90627, 90427, 4353516963074265, 4352838018024704) := by
  decide +kernel

theorem c148 : Small.chkStep 12604227768044 1000000000000 1 (295814 + 2000 + 1) = true := by
  decide +kernel

theorem w149 : walk 12610920897460 297814 90627 90427 4353516963074265 4352838018024704 2000 = some
  (91247, 91020, 4355591789509970, 4354822556478289) := by
  decide +kernel

theorem c149 : Small.chkStep 12610920897460 1000000000000 1 (297814 + 2000 + 1) = true := by
  decide +kernel

theorem w150 : walk 12617569526576 299814 91247 91020 4355591789509970 4354822556478289 2000 = some
  (91835, 91648, 4357546564733557, 4356910167102413) := by
  decide +kernel

theorem c150 : Small.chkStep 12617569526576 1000000000000 1 (299814 + 2000 + 1) = true := by
  decide +kernel

theorem w151 : walk 12624174243220 301814 91835 91648 4357546564733557 4356910167102413 2000 = some
  (92430, 92272, 4359511446267893, 4358970866376670) := by
  decide +kernel

theorem c151 : Small.chkStep 12624174243220 1000000000000 1 (301814 + 2000 + 1) = true := by
  decide +kernel

theorem w152 : walk 12630735623649 303814 92430 92272 4359511446267893 4358970866376670 2000 = some
  (93042, 92879, 4361519323123797, 4360962143661517) := by
  decide +kernel

theorem c152 : Small.chkStep 12630735623649 1000000000000 1 (303814 + 2000 + 1) = true := by
  decide +kernel

theorem w153 : walk 12637254232851 305814 93042 92879 4361519323123797 4360962143661517 2000 = some
  (93655, 93484, 4363517257597793, 4362934059661458) := by
  decide +kernel

theorem c153 : Small.chkStep 12637254232851 1000000000000 1 (305814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
