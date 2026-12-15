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

theorem w700 : walk 14153278384339 1399814 425370 425610 4823505796847941 4823676931027882 2000 =
  some (425994, 426204, 4823951252459771, 4824100969389541) := by
  decide +kernel

theorem c700 : Small.chkStep 14153278384339 1000000000000 1 (1399814 + 2000 + 1) = true := by
  decide +kernel

theorem w701 : walk 14154704089324 1401814 425994 426204 4823951252459771 4824100969389541 2000 =
  some (426614, 426798, 4824393222322795, 4824524400524389) := by
  decide +kernel

theorem c701 : Small.chkStep 14154704089324 1000000000000 1 (1401814 + 2000 + 1) = true := by
  decide +kernel

theorem w702 : walk 14156127764568 1403814 426614 426798 4824393222322795 4824524400524389 2000 =
  some (427216, 427412, 4824821748837698, 4824961468325259) := by
  decide +kernel

theorem c702 : Small.chkStep 14156127764568 1000000000000 1 (1403814 + 2000 + 1) = true := by
  decide +kernel

theorem w703 : walk 14157549415842 1405814 427216 427412 4824821748837698 4824961468325259 2000 =
  some (427837, 428007, 4825263178339540, 4825384403286995) := by
  decide +kernel

theorem c703 : Small.chkStep 14157549415842 1000000000000 1 (1405814 + 2000 + 1) = true := by
  decide +kernel

theorem w704 : walk 14158969048892 1407814 427837 428007 4825263178339540 4825384403286995 2000 =
  some (428459, 428600, 4825704683312035, 4825805326521278) := by
  decide +kernel

theorem c704 : Small.chkStep 14158969048892 1000000000000 1 (1407814 + 2000 + 1) = true := by
  decide +kernel

theorem w705 : walk 14160386669441 1409814 428459 428600 4825704683312035 4825805326521278 2000 =
  some (429078, 429197, 4826143436279159, 4826228487782021) := by
  decide +kernel

theorem c705 : Small.chkStep 14160386669441 1000000000000 1 (1409814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
