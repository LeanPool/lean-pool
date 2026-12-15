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

theorem w_48 : walk 10716084 44074 5636730230544 5634122075650 1000 = some (5647862581724,
  5645425016455) := by decide +kernel

theorem u_48 : chkStep 10716084 (10 ^ 6) 1 45075 = true := by decide +kernel

theorem w_49 : walk 10738027 45074 5647862581724 5645425016455 1000 = some (5659556067996,
  5655674504912) := by decide +kernel

theorem u_49 : chkStep 10738027 (10 ^ 6) 1 46075 = true := by decide +kernel

theorem w_50 : walk 10759498 46074 5659556067996 5655674504912 1000 = some (5670805679098,
  5665896694822) := by decide +kernel

theorem u_50 : chkStep 10759498 (10 ^ 6) 1 47075 = true := by decide +kernel

theorem w_51 : walk 10780519 47074 5670805679098 5665896694822 1000 = some (5681379189779,
  5676343621535) := by decide +kernel

theorem u_51 : chkStep 10780519 (10 ^ 6) 1 48075 = true := by decide +kernel

theorem w_52 : walk 10801106 48074 5681379189779 5676343621535 1000 = some (5691944625633,
  5686365845803) := by decide +kernel

theorem u_52 : chkStep 10801106 (10 ^ 6) 1 49075 = true := by decide +kernel

theorem w_53 : walk 10821278 49074 5691944625633 5686365845803 1000 = some (5701367450486,
  5697115365300) := by decide +kernel

theorem u_53 : chkStep 10821278 (10 ^ 6) 1 50075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
