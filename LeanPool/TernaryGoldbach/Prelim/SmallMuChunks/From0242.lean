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

theorem w242 : walk 13093583172739 483814 147067 147053 4500683447935482 4500635709368527 2000 =
  some (147707, 147629, 4502003500989406, 4501823823372308) := by
  decide +kernel

theorem c242 : Small.chkStep 13093583172739 1000000000000 1 (483814 + 2000 + 1) = true := by
  decide +kernel

theorem w243 : walk 13097691515360 485814 147707 147629 4502003500989406 4501823823372308 2000 =
  some (148275, 148278, 4503170255192579, 4503156998888825) := by
  decide +kernel

theorem c243 : Small.chkStep 13097691515360 1000000000000 1 (485814 + 2000 + 1) = true := by
  decide +kernel

theorem w244 : walk 13101783048537 487814 148275 148278 4503170255192579 4503156998888825 2000 =
  some (148894, 148874, 4504436602730224, 4504376257002633) := by
  decide +kernel

theorem c244 : Small.chkStep 13101783048537 1000000000000 1 (487814 + 2000 + 1) = true := by
  decide +kernel

theorem w245 : walk 13105857909264 489814 148894 148874 4504436602730224 4504376257002633 2000 =
  some (149490, 149492, 4505650900500618, 4505635387330664) := by
  decide +kernel

theorem c245 : Small.chkStep 13105857909264 1000000000000 1 (489814 + 2000 + 1) = true := by
  decide +kernel

theorem w246 : walk 13109916232864 491814 149490 149492 4505650900500618 4505635387330664 2000 =
  some (150101, 150099, 4506890716371154, 4506867084652924) := by
  decide +kernel

theorem c246 : Small.chkStep 13109916232864 1000000000000 1 (491814 + 2000 + 1) = true := by
  decide +kernel

theorem w247 : walk 13113958153021 493814 150101 150099 4506890716371154 4506867084652924 2000 =
  some (150676, 150740, 4508052820598967, 4508162462274107) := by
  decide +kernel

theorem c247 : Small.chkStep 13113958153021 1000000000000 1 (493814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
