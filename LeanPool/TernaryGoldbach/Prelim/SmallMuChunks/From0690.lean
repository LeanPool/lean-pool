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

theorem w690 : walk 14138908411204 1379814 419352 419462 4819175346076883 4819253551887486 2000 =
  some (419949, 420082, 4819607703015271, 4819702558268304) := by
  decide +kernel

theorem c690 : Small.chkStep 14138908411204 1000000000000 1 (1379814 + 2000 + 1) = true := by
  decide +kernel

theorem w691 : walk 14140354736524 1381814 419949 420082 4819607703015271 4819702558268304 2000 =
  some (420588, 420661, 4820069798938160, 4820121274002965) := by
  decide +kernel

theorem c691 : Small.chkStep 14140354736524 1000000000000 1 (1381814 + 2000 + 1) = true := by
  decide +kernel

theorem w692 : walk 14141798973009 1383814 420588 420661 4820069798938160 4820121274002965 2000 =
  some (421175, 421291, 4820493688919499, 4820576202284846) := by
  decide +kernel

theorem c692 : Small.chkStep 14141798973009 1000000000000 1 (1383814 + 2000 + 1) = true := by
  decide +kernel

theorem w693 : walk 14143241126683 1385814 421175 421291 4820493688919499 4820576202284846 2000 =
  some (421796, 421884, 4820941465519023, 4821003812145618) := by
  decide +kernel

theorem c693 : Small.chkStep 14143241126683 1000000000000 1 (1385814 + 2000 + 1) = true := by
  decide +kernel

theorem w694 : walk 14144681203544 1387814 421796 421884 4820941465519023 4821003812145618 2000 =
  some (422381, 422512, 4821362688373006, 4821455998485348) := by
  decide +kernel

theorem c694 : Small.chkStep 14144681203544 1000000000000 1 (1387814 + 2000 + 1) = true := by
  decide +kernel

theorem w695 : walk 14146119209565 1389814 422381 422512 4821362688373006 4821455998485348 2000 =
  some (423011, 423099, 4821815662843771, 4821878053878838) := by
  decide +kernel

theorem c695 : Small.chkStep 14146119209565 1000000000000 1 (1389814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
