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

theorem w624 : walk 14038506099145 1247814 379284 379293 4788653422028746 4788652173630979 2000 =
  some (379884, 379905, 4789133887413549, 4789142228564408) := by
  decide +kernel

theorem c624 : Small.chkStep 14038506099145 1000000000000 1 (1247814 + 2000 + 1) = true := by
  decide +kernel

theorem w625 : walk 14040105056965 1249814 379884 379905 4789133887413549 4789142228564408 2000 =
  some (380492, 380515, 4789619970193951, 4789629911486265) := by
  decide +kernel

theorem c625 : Small.chkStep 14040105056965 1000000000000 1 (1249814 + 2000 + 1) = true := by
  decide +kernel

theorem w626 : walk 14041701462201 1251814 380492 380515 4789619970193951 4789629911486265 2000 =
  some (381090, 381131, 4790097286576788, 4790121613999127) := by
  decide +kernel

theorem c626 : Small.chkStep 14041701462201 1000000000000 1 (1251814 + 2000 + 1) = true := by
  decide +kernel

theorem w627 : walk 14043295322988 1253814 381090 381131 4790097286576788 4790121613999127 2000 =
  some (381679, 381757, 4790566680070903, 4790620489350000) := by
  decide +kernel

theorem c627 : Small.chkStep 14043295322988 1000000000000 1 (1253814 + 2000 + 1) = true := by
  decide +kernel

theorem w628 : walk 14044886647424 1255814 381679 381757 4790566680070903 4790620489350000 2000 =
  some (382283, 382369, 4791047263112371, 4791107429793965) := by
  decide +kernel

theorem c628 : Small.chkStep 14044886647424 1000000000000 1 (1255814 + 2000 + 1) = true := by
  decide +kernel

theorem w629 : walk 14046475443571 1257814 382283 382369 4791047263112371 4791107429793965 2000 =
  some (382888, 382974, 4791527873105039, 4791588042888323) := by
  decide +kernel

theorem c629 : Small.chkStep 14046475443571 1000000000000 1 (1257814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
