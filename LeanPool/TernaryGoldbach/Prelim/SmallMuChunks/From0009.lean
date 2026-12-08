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

theorem w9 : walk 9894194506391 17814 5415 5418 3497049451772152 3497198753237161 2000 = some (6047,
  6002, 3530646377037765, 3528293523287216) := by
  decide +kernel

theorem c9 : Small.chkStep 9894194506391 1000000000000 1 (17814 + 2000 + 1) = true := by
  decide +kernel

theorem w10 : walk 9990353086832 19814 6047 6002 3530646377037765 3528293523287216 2000 = some
  (6634, 6632, 3558876217117175, 3558570645593785) := by
  decide +kernel

theorem c10 : Small.chkStep 9990353086832 1000000000000 1 (19814 + 2000 + 1) = true := by
  decide +kernel

theorem w11 : walk 10078070913821 21814 6634 6632 3558876217117175 3558570645593785 2000 = some
  (7222, 7258, 3584649145168353, 3586035859308996) := by
  decide +kernel

theorem c11 : Small.chkStep 10078070913821 1000000000000 1 (21814 + 2000 + 1) = true := by
  decide +kernel

theorem w12 : walk 10158710997899 23814 7222 7258 3584649145168353 3586035859308996 2000 = some
  (7841, 7854, 3609593602934066, 3610074817095789) := by
  decide +kernel

theorem c12 : Small.chkStep 10158710997899 1000000000000 1 (23814 + 2000 + 1) = true := by
  decide +kernel

theorem w13 : walk 10233330723095 25814 7841 7854 3609593602934066 3610074817095789 2000 = some
  (8463, 8451, 3632798689296395, 3632345515595255) := by
  decide +kernel

theorem c13 : Small.chkStep 10233330723095 1000000000000 1 (25814 + 2000 + 1) = true := by
  decide +kernel

theorem w14 : walk 10302766902143 27814 8463 8451 3632798689296395 3632345515595255 2000 = some
  (9079, 9052, 3654155992021040, 3653233391493254) := by
  decide +kernel

theorem c14 : Small.chkStep 10302766902143 1000000000000 1 (27814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
