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

theorem w796 : walk 14281641072191 1591814 483949 483764 4862718544474171 4862611428348876 2000 =
  some (484557, 484371, 4863100252608728, 4862992519380629) := by
  decide +kernel

theorem c796 : Small.chkStep 14281641072191 1000000000000 1 (1591814 + 2000 + 1) = true := by
  decide +kernel

theorem w797 : walk 14282895136306 1593814 484557 484371 4863100252608728 4862992519380629 2000 =
  some (485150, 484998, 4863472087059929, 4863385662087782) := by
  decide +kernel

theorem c797 : Small.chkStep 14282895136306 1000000000000 1 (1593814 + 2000 + 1) = true := by
  decide +kernel

theorem w798 : walk 14284147629714 1595814 485150 484998 4863472087059929 4863385662087782 2000 =
  some (485758, 485606, 4863852845873615, 4863766416936524) := by
  decide +kernel

theorem c798 : Small.chkStep 14284147629714 1000000000000 1 (1595814 + 2000 + 1) = true := by
  decide +kernel

theorem w799 : walk 14285398556345 1597814 485758 485606 4863852845873615 4863766416936524 2000 =
  some (486371, 486207, 4864236251626095, 4864142322476127) := by
  decide +kernel

theorem c799 : Small.chkStep 14285398556345 1000000000000 1 (1597814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
