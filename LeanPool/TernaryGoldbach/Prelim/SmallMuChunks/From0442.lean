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

theorem w442 : walk 13694263404948 883814 268577 268718 4683737831607765 4683895476753534 2000 =
  some (269190, 269316, 4684430635680336, 4684571317807401) := by
  decide +kernel

theorem c442 : Small.chkStep 13694263404948 1000000000000 1 (883814 + 2000 + 1) = true := by
  decide +kernel

theorem w443 : walk 13696518667712 885814 269190 269316 4684430635680336 4684571317807401 2000 =
  some (269797, 269926, 4685115092771847, 4685259189414629) := by
  decide +kernel

theorem c443 : Small.chkStep 13696518667712 1000000000000 1 (885814 + 2000 + 1) = true := by
  decide +kernel

theorem w444 : walk 13698768855709 887814 269797 269926 4685115092771847 4685259189414629 2000 =
  some (270404, 270539, 4685798012124964, 4685948882850633) := by
  decide +kernel

theorem c444 : Small.chkStep 13698768855709 1000000000000 1 (887814 + 2000 + 1) = true := by
  decide +kernel

theorem w445 : walk 13701013991725 889814 270404 270539 4685798012124964 4685948882850633 2000 =
  some (271004, 271156, 4686471564429855, 4686641492640474) := by
  decide +kernel

theorem c445 : Small.chkStep 13701013991725 1000000000000 1 (889814 + 2000 + 1) = true := by
  decide +kernel

theorem w446 : walk 13703254098396 891814 271004 271156 4686471564429855 4686641492640474 2000 =
  some (271584, 271791, 4687121178255420, 4687352742361269) := by
  decide +kernel

theorem c446 : Small.chkStep 13703254098396 1000000000000 1 (891814 + 2000 + 1) = true := by
  decide +kernel

theorem w447 : walk 13705489198202 893814 271584 271791 4687121178255420 4687352742361269 2000 =
  some (272179, 272412, 4687786122045474, 4688046734384007) := by
  decide +kernel

theorem c447 : Small.chkStep 13705489198202 1000000000000 1 (893814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
