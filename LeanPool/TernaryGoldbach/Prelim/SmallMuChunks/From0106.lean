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

theorem w106 : walk 12272866434842 211814 64354 64417 4249463730461527 4249734030641742 2000 = some
  (64987, 64993, 4252438057557181, 4252440726961895) := by
  decide +kernel

theorem c106 : Small.chkStep 12272866434842 1000000000000 1 (211814 + 2000 + 1) = true := by
  decide +kernel

theorem w107 : walk 12282176838898 213814 64987 64993 4252438057557181 4252440726961895 2000 = some
  (65597, 65607, 4255277690171089, 4255299030893925) := by
  decide +kernel

theorem c107 : Small.chkStep 12282176838898 1000000000000 1 (213814 + 2000 + 1) = true := by
  decide +kernel

theorem w108 : walk 12291401358336 215814 65597 65607 4255277690171089 4255299030893925 2000 = some
  (66195, 66221, 4258035670199165, 4258131068495910) := by
  decide +kernel

theorem c108 : Small.chkStep 12291401358336 1000000000000 1 (215814 + 2000 + 1) = true := by
  decide +kernel

theorem w109 : walk 12300541563184 217814 66195 66221 4258035670199165 4258131068495910 2000 = some
  (66804, 66827, 4260819176004379, 4260900157937081) := by
  decide +kernel

theorem c109 : Small.chkStep 12300541563184 1000000000000 1 (217814 + 2000 + 1) = true := by
  decide +kernel

theorem w110 : walk 12309598980808 219814 66804 66827 4260819176004379 4260900157937081 2000 = some
  (67385, 67461, 4263450401718602, 4263771259749095) := by
  decide +kernel

theorem c110 : Small.chkStep 12309598980808 1000000000000 1 (219814 + 2000 + 1) = true := by
  decide +kernel

theorem w111 : walk 12318575097445 221814 67385 67461 4263450401718602 4263771259749095 2000 = some
  (67989, 68072, 4266161204115860, 4266513438974701) := by
  decide +kernel

theorem c111 : Small.chkStep 12318575097445 1000000000000 1 (221814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
