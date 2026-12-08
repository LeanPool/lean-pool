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

theorem w584 : walk 13972356175984 1167814 354948 354989 4768498293875749 4768521393461891 2000 =
  some (355541, 355614, 4769005646569479, 4769056121203907) := by
  decide +kernel

theorem c584 : Small.chkStep 13972356175984 1000000000000 1 (1167814 + 2000 + 1) = true := by
  decide +kernel

theorem w585 : walk 13974064388213 1169814 355541 355614 4769005646569479 4769056121203907 2000 =
  some (356170, 356199, 4769542880479392, 4769555774269292) := by
  decide +kernel

theorem c585 : Small.chkStep 13974064388213 1000000000000 1 (1169814 + 2000 + 1) = true := by
  decide +kernel

theorem w586 : walk 13975769687428 1171814 356170 356199 4769542880479392 4769555774269292 2000 =
  some (356805, 356783, 4770084301590787, 4770053733169225) := by
  decide +kernel

theorem c586 : Small.chkStep 13975769687428 1000000000000 1 (1171814 + 2000 + 1) = true := by
  decide +kernel

theorem w587 : walk 13977472083548 1173814 356805 356783 4770084301590787 4770053733169225 2000 =
  some (357412, 357393, 4770600977861962, 4770572963998517) := by
  decide +kernel

theorem c587 : Small.chkStep 13977472083548 1000000000000 1 (1173814 + 2000 + 1) = true := by
  decide +kernel

theorem w588 : walk 13979171586440 1175814 357412 357393 4770600977861962 4770572963998517 2000 =
  some (358009, 358012, 4771108278726403, 4771098962062499) := by
  decide +kernel

theorem c588 : Small.chkStep 13979171586440 1000000000000 1 (1175814 + 2000 + 1) = true := by
  decide +kernel

theorem w589 : walk 13980868205922 1177814 358009 358012 4771108278726403 4771098962062499 2000 =
  some (358597, 358641, 4771607086730518, 4771632547846762) := by
  decide +kernel

theorem c589 : Small.chkStep 13980868205922 1000000000000 1 (1177814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
