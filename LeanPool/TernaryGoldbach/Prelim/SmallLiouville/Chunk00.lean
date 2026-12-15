/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Checker

/-!
# Kernel replay of a segment of the Liouville certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim.Small (chkStep)

theorem w_0 : walk 693148 0 0 0 1 = some (1000000000000, 0) := by decide +kernel

theorem u_0 : chkStep 693148 (10 ^ 6) 1 2 = true := by decide +kernel

theorem w_1 : walk 1945911 1 1000000000000 0 5 = some (1416666666666, 1033333333333) := by
  decide +kernel

theorem u_1 : chkStep 1945911 (10 ^ 6) 1 7 = true := by decide +kernel

theorem w_2 : walk 2995733 6 1416666666666 1033333333333 13 = some (1828373015871, 1719366641268) :=
  by decide +kernel

theorem u_2 : chkStep 2995733 (10 ^ 6) 1 20 = true := by decide +kernel

theorem w_3 : walk 4317489 19 1828373015871 1719366641268 55 = some (2477505067336, 2410517229857)
  := by decide +kernel

theorem u_3 : chkStep 4317489 (10 ^ 6) 1 75 = true := by decide +kernel

theorem w_4 : walk 6980077 74 2477505067336 2410517229857 1000 = some (3786133200820, 3770693215793)
  := by decide +kernel

theorem u_4 : chkStep 6980077 (10 ^ 6) 1 1075 = true := by decide +kernel

theorem w_5 : walk 7637717 1074 3786133200820 3770693215793 1000 = some (4116684851431,
  4098006261995) := by decide +kernel

theorem u_5 : chkStep 7637717 (10 ^ 6) 1 2075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
