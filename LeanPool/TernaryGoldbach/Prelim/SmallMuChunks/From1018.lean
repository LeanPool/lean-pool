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

theorem w1018 : walk 14527388714195 2035814 618621 619027 4937354352201498 4937546806989257 2000 =
  some (619238, 619632, 4937657276524954, 4937843839306271) := by
  decide +kernel

theorem c1018 : Small.chkStep 14527388714195 1000000000000 1 (2035814 + 2000 + 1) = true := by
  decide +kernel

theorem w1019 : walk 14528369676254 2037814 619238 619632 4937657276524954 4937843839306271 2000 =
  some (619894, 620191, 4937979029186799, 4938118020672973) := by
  decide +kernel

theorem c1019 : Small.chkStep 14528369676254 1000000000000 1 (2037814 + 2000 + 1) = true := by
  decide +kernel

theorem w1020 : walk 14529349676969 2039814 619894 620191 4937979029186799 4938118020672973 2000 =
  some (620497, 620803, 4938274496731497, 4938417903029296) := by
  decide +kernel

theorem c1020 : Small.chkStep 14529349676969 1000000000000 1 (2039814 + 2000 + 1) = true := by
  decide +kernel

theorem w1021 : walk 14530328718224 2041814 620497 620803 4938274496731497 4938417903029296 2000 =
  some (621111, 621403, 4938575063732295, 4938711614505972) := by
  decide +kernel

theorem c1021 : Small.chkStep 14530328718224 1000000000000 1 (2041814 + 2000 + 1) = true := by
  decide +kernel

theorem w1022 : walk 14531306801893 2043814 621111 621403 4938575063732295 4938711614505972 2000 =
  some (621716, 622018, 4938870937521200, 4939012371852311) := by
  decide +kernel

theorem c1022 : Small.chkStep 14531306801893 1000000000000 1 (2043814 + 2000 + 1) = true := by
  decide +kernel

theorem w1023 : walk 14532283929850 2045814 621716 622018 4938870937521200 4939012371852311 2000 =
  some (622346, 622604, 4939178731692086, 4939298670716180) := by
  decide +kernel

theorem c1023 : Small.chkStep 14532283929850 1000000000000 1 (2045814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
