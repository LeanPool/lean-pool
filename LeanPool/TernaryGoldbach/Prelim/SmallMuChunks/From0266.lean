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

theorem w266 : walk 13187804616731 531814 161610 161698 4529341298964470 4529497801713328 2000 =
  some (162219, 162303, 4530484226042203, 4530633339901546) := by
  decide +kernel

theorem c266 : Small.chkStep 13187804616731 1000000000000 1 (531814 + 2000 + 1) = true := by
  decide +kernel

theorem w267 : walk 13191544231983 533814 162219 162303 4530484226042203 4530633339901546 2000 =
  some (162847, 162895, 4531658371377217, 4531740348952597) := by
  decide +kernel

theorem c267 : Small.chkStep 13191544231983 1000000000000 1 (533814 + 2000 + 1) = true := by
  decide +kernel

theorem w268 : walk 13195269914599 535814 162847 162895 4531658371377217 4531740348952597 2000 =
  some (163436, 163523, 4532755556877332, 4532910224105107) := by
  decide +kernel

theorem c268 : Small.chkStep 13195269914599 1000000000000 1 (535814 + 2000 + 1) = true := by
  decide +kernel

theorem w269 : walk 13198981768011 537814 163436 163523 4532755556877332 4532910224105107 2000 =
  some (164066, 164109, 4533924794870087, 4533997796199409) := by
  decide +kernel

theorem c269 : Small.chkStep 13198981768011 1000000000000 1 (537814 + 2000 + 1) = true := by
  decide +kernel

theorem w270 : walk 13202679894504 539814 164066 164109 4533924794870087 4533997796199409 2000 =
  some (164669, 164721, 4535039782225676, 4535129414913992) := by
  decide +kernel

theorem c270 : Small.chkStep 13202679894504 1000000000000 1 (539814 + 2000 + 1) = true := by
  decide +kernel

theorem w271 : walk 13206364395232 541814 164669 164721 4535039782225676 4535129414913992 2000 =
  some (165271, 165332, 4536148858110746, 4536254998560868) := by
  decide +kernel

theorem c271 : Small.chkStep 13206364395232 1000000000000 1 (541814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
