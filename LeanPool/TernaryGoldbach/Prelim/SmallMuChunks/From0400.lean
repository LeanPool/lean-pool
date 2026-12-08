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

theorem w400 : walk 13594633187686 799814 243099 243127 4653449848318071 4653467474626568 2000 =
  some (243685, 243757, 4654181611376374, 4654254167250746) := by
  decide +kernel

theorem c400 : Small.chkStep 13594633187686 1000000000000 1 (799814 + 2000 + 1) = true := by
  decide +kernel

theorem w401 : walk 13597124422945 801814 243685 243757 4654181611376374 4654254167250746 2000 =
  some (244327, 244335, 4654981284956008, 4654974147375187) := by
  decide +kernel

theorem c401 : Small.chkStep 13597124422945 1000000000000 1 (801814 + 2000 + 1) = true := by
  decide +kernel

theorem w402 : walk 13599609467371 803814 244327 244335 4654981284956008 4654974147375187 2000 =
  some (244898, 244980, 4655690773207512, 4655775566969194) := by
  decide +kernel

theorem c402 : Small.chkStep 13599609467371 1000000000000 1 (803814 + 2000 + 1) = true := by
  decide +kernel

theorem w403 : walk 13602088351656 805814 244898 244980 4655690773207512 4655775566969194 2000 =
  some (245529, 245567, 4656472848655751, 4656503129053907) := by
  decide +kernel

theorem c403 : Small.chkStep 13602088351656 1000000000000 1 (805814 + 2000 + 1) = true := by
  decide +kernel

theorem w404 : walk 13604561106265 807814 245529 245567 4656472848655751 4656503129053907 2000 =
  some (246124, 246186, 4657208513557740, 4657268420725341) := by
  decide +kernel

theorem c404 : Small.chkStep 13604561106265 1000000000000 1 (807814 + 2000 + 1) = true := by
  decide +kernel

theorem w405 : walk 13607027761438 809814 246124 246186 4657208513557740 4657268420725341 2000 =
  some (246728, 246794, 4657953437723953, 4658018291580304) := by
  decide +kernel

theorem c405 : Small.chkStep 13607027761438 1000000000000 1 (809814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
