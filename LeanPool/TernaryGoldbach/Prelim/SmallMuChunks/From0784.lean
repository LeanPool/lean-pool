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

theorem w784 : walk 14266468336806 1567814 476560 476564 4858041454916325 4858053692557715 2000 =
  some (477192, 477147, 4858444310733614, 4858425306407975) := by
  decide +kernel

theorem c784 : Small.chkStep 14266468336806 1000000000000 1 (1567814 + 2000 + 1) = true := by
  decide +kernel

theorem w785 : walk 14267741561387 1569814 477192 477147 4858444310733614 4858425306407975 2000 =
  some (477790, 477764, 4858824999371337, 4858818100841422) := by
  decide +kernel

theorem c785 : Small.chkStep 14267741561387 1000000000000 1 (1569814 + 2000 + 1) = true := by
  decide +kernel

theorem w786 : walk 14269013166929 1571814 477790 477764 4858824999371337 4858818100841422 2000 =
  some (478380, 478390, 4859200119181603, 4859216117544839) := by
  decide +kernel

theorem c786 : Small.chkStep 14269013166929 1000000000000 1 (1571814 + 2000 + 1) = true := by
  decide +kernel

theorem w787 : walk 14270283157543 1573814 478380 478390 4859200119181603 4859216117544839 2000 =
  some (478982, 479011, 4859582386034613, 4859610450443545) := by
  decide +kernel

theorem c787 : Small.chkStep 14270283157543 1000000000000 1 (1573814 + 2000 + 1) = true := by
  decide +kernel

theorem w788 : walk 14271551537326 1575814 478982 479011 4859582386034613 4859610450443545 2000 =
  some (479622, 479585, 4859988268553057, 4859974474614947) := by
  decide +kernel

theorem c788 : Small.chkStep 14271551537326 1000000000000 1 (1575814 + 2000 + 1) = true := by
  decide +kernel

theorem w789 : walk 14272818310360 1577814 479622 479585 4859988268553057 4859974474614947 2000 =
  some (480244, 480179, 4860382240121054, 4860350700199755) := by
  decide +kernel

theorem c789 : Small.chkStep 14272818310360 1000000000000 1 (1577814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
