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

theorem w190 : walk 12852691477930 379814 115462 115436 4427124560675861 4427072700459511 2000 =
  some (116067, 116045, 4428713278434645, 4428671910183211) := by
  decide +kernel

theorem c190 : Small.chkStep 12852691477930 1000000000000 1 (379814 + 2000 + 1) = true := by
  decide +kernel

theorem w191 : walk 12857915945501 381814 116067 116045 4428713278434645 4428671910183211 2000 =
  some (116665, 116665, 4430275443219689, 4430291468099250) := by
  decide +kernel

theorem c191 : Small.chkStep 12857915945501 1000000000000 1 (381814 + 2000 + 1) = true := by
  decide +kernel

theorem w192 : walk 12863113259811 383814 116665 116665 4430275443219689 4430291468099250 2000 =
  some (117284, 117269, 4431883965245309, 4431861109046010) := by
  decide +kernel

theorem c192 : Small.chkStep 12863113259811 1000000000000 1 (383814 + 2000 + 1) = true := by
  decide +kernel

theorem w193 : walk 12868283701649 385814 117284 117269 4431883965245309 4431861109046010 2000 =
  some (117906, 117855, 4433491913457599, 4433376102007018) := by
  decide +kernel

theorem c193 : Small.chkStep 12868283701649 1000000000000 1 (385814 + 2000 + 1) = true := by
  decide +kernel

theorem w194 : walk 12873427547474 387814 117906 117855 4433491913457599 4433376102007018 2000 =
  some (118523, 118458, 4435078800840368, 4434926945178490) := by
  decide +kernel

theorem c194 : Small.chkStep 12873427547474 1000000000000 1 (387814 + 2000 + 1) = true := by
  decide +kernel

theorem w195 : walk 12878545069498 389814 118523 118458 4435078800840368 4434926945178490 2000 =
  some (119122, 119073, 4436611431931124, 4436500648312787) := by
  decide +kernel

theorem c195 : Small.chkStep 12878545069498 1000000000000 1 (389814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
