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

theorem w196 : walk 12883636535775 391814 119122 119073 4436611431931124 4436500648312787 2000 =
  some (119695, 119716, 4438070112211513, 4438137562179471) := by
  decide +kernel

theorem c196 : Small.chkStep 12883636535775 1000000000000 1 (391814 + 2000 + 1) = true := by
  decide +kernel

theorem w197 : walk 12888702210287 393814 119695 119716 4438070112211513 4438137562179471 2000 =
  some (120297, 120325, 4439594791980963, 4439680135049447) := by
  decide +kernel

theorem c197 : Small.chkStep 12888702210287 1000000000000 1 (393814 + 2000 + 1) = true := by
  decide +kernel

theorem w198 : walk 12893742353023 395814 120297 120325 4439594791980963 4439680135049447 2000 =
  some (120924, 120917, 4441174889301072, 4441171972097668) := by
  decide +kernel

theorem c198 : Small.chkStep 12893742353023 1000000000000 1 (395814 + 2000 + 1) = true := by
  decide +kernel

theorem w199 : walk 12898757220060 397814 120924 120917 4441174889301072 4441171972097668 2000 =
  some (121539, 121513, 4442716979072830, 4442666361850551) := by
  decide +kernel

theorem c199 : Small.chkStep 12898757220060 1000000000000 1 (397814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
