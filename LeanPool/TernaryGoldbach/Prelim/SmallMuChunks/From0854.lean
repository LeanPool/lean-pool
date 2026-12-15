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

theorem w854 : walk 14351895736311 1707814 519142 519086 4884059632771050 4884029310284702 2000 =
  some (519747, 519697, 4884413675615513, 4884386870892217) := by
  decide +kernel

theorem c854 : Small.chkStep 14351895736311 1000000000000 1 (1707814 + 2000 + 1) = true := by
  decide +kernel

theorem w855 : walk 14353064769917 1709814 519747 519697 4884413675615513 4884386870892217 2000 =
  some (520369, 520289, 4884777238660195, 4884732910584488) := by
  decide +kernel

theorem c855 : Small.chkStep 14353064769917 1000000000000 1 (1709814 + 2000 + 1) = true := by
  decide +kernel

theorem w856 : walk 14354232438478 1711814 520369 520289 4884777238660195 4884732910584488 2000 =
  some (521012, 520866, 4885152643575840, 4885069784580923) := by
  decide +kernel

theorem c856 : Small.chkStep 14354232438478 1000000000000 1 (1711814 + 2000 + 1) = true := by
  decide +kernel

theorem w857 : walk 14355398745180 1713814 521012 520866 4885152643575840 4885069784580923 2000 =
  some (521597, 521500, 4885493790777453, 4885439502227290) := by
  decide +kernel

theorem c857 : Small.chkStep 14355398745180 1000000000000 1 (1713814 + 2000 + 1) = true := by
  decide +kernel

theorem w858 : walk 14356563693195 1715814 521597 521500 4885493790777453 4885439502227290 2000 =
  some (522211, 522099, 4885851424614822, 4885788408121994) := by
  decide +kernel

theorem c858 : Small.chkStep 14356563693195 1000000000000 1 (1715814 + 2000 + 1) = true := by
  decide +kernel

theorem w859 : walk 14357727285685 1717814 522211 522099 4885851424614822 4885788408121994 2000 =
  some (522834, 522692, 4886213886082549, 4886133410516517) := by
  decide +kernel

theorem c859 : Small.chkStep 14357727285685 1000000000000 1 (1717814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
