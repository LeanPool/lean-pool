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

theorem w896 : walk 14399855195587 1791814 544916 544385 4898792373717159 4898489829191146 2000 =
  some (545525, 544989, 4899132058759487, 4898826733637942) := by
  decide +kernel

theorem c896 : Small.chkStep 14399855195587 1000000000000 1 (1791814 + 2000 + 1) = true := by
  decide +kernel

theorem w897 : walk 14400969516677 1793814 545525 544989 4899132058759487 4898826733637942 2000 =
  some (546123, 545607, 4899465240833117, 4899171057792437) := by
  decide +kernel

theorem c897 : Small.chkStep 14400969516677 1000000000000 1 (1793814 + 2000 + 1) = true := by
  decide +kernel

theorem w898 : walk 14402082597437 1795814 546123 545607 4899465240833117 4899171057792437 2000 =
  some (546724, 546223, 4899799722984893, 4899513885581558) := by
  decide +kernel

theorem c898 : Small.chkStep 14402082597437 1000000000000 1 (1795814 + 2000 + 1) = true := by
  decide +kernel

theorem w899 : walk 14403194440626 1797814 546724 546223 4899799722984893 4899513885581558 2000 =
  some (547286, 546876, 4900112152478236, 4899876900010600) := by
  decide +kernel

theorem c899 : Small.chkStep 14403194440626 1000000000000 1 (1797814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
