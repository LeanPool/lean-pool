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

theorem w906 : walk 14410942920712 1811814 550917 550540 4902122886015719 4901905898344528 2000 =
  some (551523, 551151, 4902457172141464, 4902242943734008) := by
  decide +kernel

theorem c906 : Small.chkStep 14410942920712 1000000000000 1 (1811814 + 2000 + 1) = true := by
  decide +kernel

theorem w907 : walk 14412044961527 1813814 551523 551151 4902457172141464 4902242943734008 2000 =
  some (552128, 551764, 4902790541975963, 4902580717467557) := by
  decide +kernel

theorem c907 : Small.chkStep 14412044961527 1000000000000 1 (1813814 + 2000 + 1) = true := by
  decide +kernel

theorem w908 : walk 14413145789185 1815814 552128 551764 4902790541975963 4902580717467557 2000 =
  some (552728, 552376, 4903120786551714, 4902917574126377) := by
  decide +kernel

theorem c908 : Small.chkStep 14413145789185 1000000000000 1 (1815814 + 2000 + 1) = true := by
  decide +kernel

theorem w909 : walk 14414245406354 1817814 552728 552376 4903120786551714 4902917574126377 2000 =
  some (553370, 552951, 4903473764510357, 4903233713808299) := by
  decide +kernel

theorem c909 : Small.chkStep 14414245406354 1000000000000 1 (1817814 + 2000 + 1) = true := by
  decide +kernel

theorem w910 : walk 14415343815694 1819814 553370 552951 4903473764510357 4903233713808299 2000 =
  some (553971, 553566, 4903803835446781, 4903571475771276) := by
  decide +kernel

theorem c910 : Small.chkStep 14415343815694 1000000000000 1 (1819814 + 2000 + 1) = true := by
  decide +kernel

theorem w911 : walk 14416441019854 1821814 553971 553566 4903803835446781 4903571475771276 2000 =
  some (554565, 554194, 4904129706212963, 4903915996309607) := by
  decide +kernel

theorem c911 : Small.chkStep 14416441019854 1000000000000 1 (1821814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
