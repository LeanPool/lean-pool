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

theorem w766 : walk 14243268654717 1531814 465522 465710 4850919049398482 4851049965799341 2000 =
  some (466142, 466302, 4851323532992215, 4851436183929524) := by
  decide +kernel

theorem c766 : Small.chkStep 14243268654717 1000000000000 1 (1531814 + 2000 + 1) = true := by
  decide +kernel

theorem w767 : walk 14244571743547 1533814 466142 466302 4851323532992215 4851436183929524 2000 =
  some (466736, 466922, 4851710557430683, 4851840135405948) := by
  decide +kernel

theorem c767 : Small.chkStep 14244571743547 1000000000000 1 (1533814 + 2000 + 1) = true := by
  decide +kernel

theorem w768 : walk 14245873136547 1535814 466736 466922 4851710557430683 4851840135405948 2000 =
  some (467358, 467519, 4852115282593568, 4852228609129864) := by
  decide +kernel

theorem c768 : Small.chkStep 14245873136547 1000000000000 1 (1535814 + 2000 + 1) = true := by
  decide +kernel

theorem w769 : walk 14247172838123 1537814 467358 467519 4852115282593568 4852228609129864 2000 =
  some (467963, 468129, 4852508438633940, 4852625020788324) := by
  decide +kernel

theorem c769 : Small.chkStep 14247172838123 1000000000000 1 (1537814 + 2000 + 1) = true := by
  decide +kernel

theorem w770 : walk 14248470852668 1539814 467963 468129 4852508438633940 4852625020788324 2000 =
  some (468584, 468724, 4852911471852654, 4853011182052331) := by
  decide +kernel

theorem c770 : Small.chkStep 14248470852668 1000000000000 1 (1539814 + 2000 + 1) = true := by
  decide +kernel

theorem w771 : walk 14249767184555 1541814 468584 468724 4852911471852654 4853011182052331 2000 =
  some (469196, 469332, 4853308152848900, 4853405262313790) := by
  decide +kernel

theorem c771 : Small.chkStep 14249767184555 1000000000000 1 (1541814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
