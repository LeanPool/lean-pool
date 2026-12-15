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

theorem w118 : walk 12379248340169 235814 71659 71704 4282131835692813 4282323187210400 2000 = some
  (72276, 72299, 4284737187743404, 4284835809973357) := by
  decide +kernel

theorem c118 : Small.chkStep 12379248340169 1000000000000 1 (235814 + 2000 + 1) = true := by
  decide +kernel

theorem w119 : walk 12387623072449 237814 72276 72299 4284737187743404 4284835809973357 2000 = some
  (72885, 72907, 4287287179126038, 4287381851948013) := by
  decide +kernel

theorem c119 : Small.chkStep 12387623072449 1000000000000 1 (237814 + 2000 + 1) = true := by
  decide +kernel

theorem w120 : walk 12395928250681 239814 72885 72907 4287287179126038 4287381851948013 2000 = some
  (73482, 73525, 4289766225259136, 4289948178825984) := by
  decide +kernel

theorem c120 : Small.chkStep 12395928250681 1000000000000 1 (239814 + 2000 + 1) = true := by
  decide +kernel

theorem w121 : walk 12404165020680 241814 73482 73525 4289766225259136 4289948178825984 2000 = some
  (74107, 74113, 4292340242448096, 4292369761282327) := by
  decide +kernel

theorem c121 : Small.chkStep 12404165020680 1000000000000 1 (241814 + 2000 + 1) = true := by
  decide +kernel

theorem w122 : walk 12412334500179 243814 74107 74113 4292340242448096 4292369761282327 2000 = some
  (74709, 74724, 4294799273640164, 4294865469876288) := by
  decide +kernel

theorem c122 : Small.chkStep 12412334500179 1000000000000 1 (243814 + 2000 + 1) = true := by
  decide +kernel

theorem w123 : walk 12420437779735 245814 74709 74724 4294799273640164 4294865469876288 2000 = some
  (75329, 75321, 4297311351776516, 4297284215025160) := by
  decide +kernel

theorem c123 : Small.chkStep 12420437779735 1000000000000 1 (245814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
