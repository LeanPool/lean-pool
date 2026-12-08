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

theorem w806 : walk 14294111500005 1611814 490036 489843 4866518526482335 4866406667149309 2000 =
  some (490643, 490450, 4866894888536999, 4866783024662378) := by
  decide +kernel

theorem c806 : Small.chkStep 14294111500005 1000000000000 1 (1611814 + 2000 + 1) = true := by
  decide +kernel

theorem w807 : walk 14295350032131 1613814 490643 490450 4866894888536999 4866783024662378 2000 =
  some (491261, 491055, 4867277595506702, 4867157679772961) := by
  decide +kernel

theorem c807 : Small.chkStep 14295350032131 1000000000000 1 (1613814 + 2000 + 1) = true := by
  decide +kernel

theorem w808 : walk 14296587032193 1615814 491261 491055 4867277595506702 4867157679772961 2000 =
  some (491860, 491673, 4867648076442907, 4867539913183388) := by
  decide +kernel

theorem c808 : Small.chkStep 14296587032193 1000000000000 1 (1615814 + 2000 + 1) = true := by
  decide +kernel

theorem w809 : walk 14297822503976 1617814 491860 491673 4867648076442907 4867539913183388 2000 =
  some (492472, 492280, 4868026124435172, 4867914885342565) := by
  decide +kernel

theorem c809 : Small.chkStep 14297822503976 1000000000000 1 (1617814 + 2000 + 1) = true := by
  decide +kernel

theorem w810 : walk 14299056451252 1619814 492472 492280 4868026124435172 4867914885342565 2000 =
  some (493086, 492880, 4868404942376531, 4868285072900691) := by
  decide +kernel

theorem c810 : Small.chkStep 14299056451252 1000000000000 1 (1619814 + 2000 + 1) = true := by
  decide +kernel

theorem w811 : walk 14300288877778 1621814 493086 492880 4868404942376531 4868285072900691 2000 =
  some (493699, 493478, 4868782676509701, 4868653572857139) := by
  decide +kernel

theorem c811 : Small.chkStep 14300288877778 1000000000000 1 (1621814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
