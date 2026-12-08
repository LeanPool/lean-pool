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

theorem w772 : walk 14251061838141 1543814 469196 469332 4853308152848900 4853405262313790 2000 =
  some (469805, 469935, 4853702378047541, 4853795596787607) := by
  decide +kernel

theorem c772 : Small.chkStep 14251061838141 1000000000000 1 (1543814 + 2000 + 1) = true := by
  decide +kernel

theorem w773 : walk 14252354817766 1545814 469805 469935 4853702378047541 4853795596787607 2000 =
  some (470432, 470529, 4854107723712647, 4854179615479284) := by
  decide +kernel

theorem c773 : Small.chkStep 14252354817766 1000000000000 1 (1545814 + 2000 + 1) = true := by
  decide +kernel

theorem w774 : walk 14253646127753 1547814 470432 470529 4854107723712647 4854179615479284 2000 =
  some (471043, 471136, 4854502209442056, 4854571535982822) := by
  decide +kernel

theorem c774 : Small.chkStep 14253646127753 1000000000000 1 (1547814 + 2000 + 1) = true := by
  decide +kernel

theorem w775 : walk 14254935772409 1549814 471043 471136 4854502209442056 4854571535982822 2000 =
  some (471659, 471730, 4854899414149105, 4854954566158973) := by
  decide +kernel

theorem c775 : Small.chkStep 14254935772409 1000000000000 1 (1549814 + 2000 + 1) = true := by
  decide +kernel

theorem w776 : walk 14256223756024 1551814 471659 471730 4854899414149105 4854954566158973 2000 =
  some (472252, 472356, 4855281304820700, 4855357701455598) := by
  decide +kernel

theorem c776 : Small.chkStep 14256223756024 1000000000000 1 (1551814 + 2000 + 1) = true := by
  decide +kernel

theorem w777 : walk 14257510082870 1553814 472252 472356 4855281304820700 4855357701455598 2000 =
  some (472865, 472960, 4855675576326607, 4855746159121843) := by
  decide +kernel

theorem c777 : Small.chkStep 14257510082870 1000000000000 1 (1553814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
