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

theorem w218 : walk 12989551727147 435814 132434 132491 4468820770536633 4468946505883687 2000 =
  some (133046, 133097, 4470221836330495, 4470333814168149) := by
  decide +kernel

theorem c218 : Small.chkStep 12989551727147 1000000000000 1 (435814 + 2000 + 1) = true := by
  decide +kernel

theorem w219 : walk 12994109464415 437814 133046 133097 4470221836330495 4470333814168149 2000 =
  some (133679, 133685, 4471664441625090, 4471673707226127) := by
  decide +kernel

theorem c219 : Small.chkStep 12994109464415 1000000000000 1 (437814 + 2000 + 1) = true := by
  decide +kernel

theorem w220 : walk 12998646522928 439814 133679 133685 4471664441625090 4471673707226127 2000 =
  some (134284, 134295, 4473036886704913, 4473057504252137) := by
  decide +kernel

theorem c220 : Small.chkStep 12998646522928 1000000000000 1 (439814 + 2000 + 1) = true := by
  decide +kernel

theorem w221 : walk 13003163088679 441814 134284 134295 4473036886704913 4473057504252137 2000 =
  some (134874, 134923, 4474369291969827, 4474475675486522) := by
  decide +kernel

theorem c221 : Small.chkStep 13003163088679 1000000000000 1 (441814 + 2000 + 1) = true := by
  decide +kernel

theorem w222 : walk 13007659347504 443814 134874 134923 4474369291969827 4474475675486522 2000 =
  some (135486, 135527, 4475745147217579, 4475833535681189) := by
  decide +kernel

theorem c222 : Small.chkStep 13007659347504 1000000000000 1 (443814 + 2000 + 1) = true := by
  decide +kernel

theorem w223 : walk 13012135480444 445814 135486 135527 4475745147217579 4475833535681189 2000 =
  some (136133, 136096, 4477193180370576, 4477106969073742) := by
  decide +kernel

theorem c223 : Small.chkStep 13012135480444 1000000000000 1 (445814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
