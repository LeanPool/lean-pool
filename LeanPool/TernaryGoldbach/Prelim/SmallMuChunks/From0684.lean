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

theorem w684 : walk 14130186253009 1367814 415775 415752 4816571594463043 4816553063056986 2000 =
  some (416358, 416385, 4816997506733968, 4817015507796164) := by
  decide +kernel

theorem c684 : Small.chkStep 14130186253009 1000000000000 1 (1367814 + 2000 + 1) = true := by
  decide +kernel

theorem w685 : walk 14131645239346 1369814 416358 416385 4816997506733968 4817015507796164 2000 =
  some (416963, 416989, 4817438854198591, 4817456119423925) := by
  decide +kernel

theorem c685 : Small.chkStep 14131645239346 1000000000000 1 (1369814 + 2000 + 1) = true := by
  decide +kernel

theorem w686 : walk 14133102100142 1371814 416963 416989 4817438854198591 4817456119423925 2000 =
  some (417568, 417604, 4817879564832331, 4817904094929579) := by
  decide +kernel

theorem c686 : Small.chkStep 14133102100142 1000000000000 1 (1371814 + 2000 + 1) = true := by
  decide +kernel

theorem w687 : walk 14134556841582 1373814 417568 417604 4817879564832331 4817904094929579 2000 =
  some (418181, 418208, 4818325433769867, 4818343434350598) := by
  decide +kernel

theorem c687 : Small.chkStep 14134556841582 1000000000000 1 (1373814 + 2000 + 1) = true := by
  decide +kernel

theorem w688 : walk 14136009469823 1375814 418181 418208 4818325433769867 4818343434350598 2000 =
  some (418783, 418818, 4818762675871740, 4818786483043236) := by
  decide +kernel

theorem c688 : Small.chkStep 14136009469823 1000000000000 1 (1375814 + 2000 + 1) = true := by
  decide +kernel

theorem w689 : walk 14137459990995 1377814 418783 418818 4818762675871740 4818786483043236 2000 =
  some (419352, 419462, 4819175346076883, 4819253551887486) := by
  decide +kernel

theorem c689 : Small.chkStep 14137459990995 1000000000000 1 (1377814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
