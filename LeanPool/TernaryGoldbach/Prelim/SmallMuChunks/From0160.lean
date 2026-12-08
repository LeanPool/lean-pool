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

theorem w160 : walk 12681732125971 319814 97259 97177 4375003267499575 4374703259767210 2000 = some
  (97839, 97809, 4376811036583406, 4376673365672262) := by
  decide +kernel

theorem c160 : Small.chkStep 12681732125971 1000000000000 1 (319814 + 2000 + 1) = true := by
  decide +kernel

theorem w161 : walk 12687927644760 321814 97839 97809 4376811036583406 4376673365672262 2000 = some
  (98421, 98444, 4378613836270692, 4378640538539165) := by
  decide +kernel

theorem c161 : Small.chkStep 12687927644760 1000000000000 1 (321814 + 2000 + 1) = true := by
  decide +kernel

theorem w162 : walk 12694085015322 323814 98421 98444 4378613836270692 4378640538539165 2000 = some
  (99015, 99067, 4380442381987411, 4380558714689428) := by
  decide +kernel

theorem c162 : Small.chkStep 12694085015322 1000000000000 1 (323814 + 2000 + 1) = true := by
  decide +kernel

theorem w163 : walk 12700204704572 325814 99015 99067 4380442381987411 4380558714689428 2000 = some
  (99603, 99690, 4382241595935407, 4382465003138310) := by
  decide +kernel

theorem c163 : Small.chkStep 12700204704572 1000000000000 1 (325814 + 2000 + 1) = true := by
  decide +kernel

theorem w164 : walk 12706287170903 327814 99603 99690 4382241595935407 4382465003138310 2000 = some
  (100215, 100295, 4384102864599913, 4384304924031542) := by
  decide +kernel

theorem c164 : Small.chkStep 12706287170903 1000000000000 1 (327814 + 2000 + 1) = true := by
  decide +kernel

theorem w165 : walk 12712332864394 329814 100215 100295 4384102864599913 4384304924031542 2000 =
  some (100800, 100922, 4385871107992690, 4386200405847856) := by
  decide +kernel

theorem c165 : Small.chkStep 12712332864394 1000000000000 1 (329814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
