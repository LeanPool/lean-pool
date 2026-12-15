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

theorem w_84 : walk 11303131 80074 5935521257715 5932407098070 1000 = some (5941640684728,
  5938698704270) := by decide +kernel

theorem u_84 : chkStep 11303131 (10 ^ 6) 1 81075 = true := by decide +kernel

theorem w_85 : walk 11315390 81074 5941640684728 5938698704270 1000 = some (5947659991327,
  5944938283513) := by decide +kernel

theorem u_85 : chkStep 11315390 (10 ^ 6) 1 82075 = true := by decide +kernel

theorem w_86 : walk 11327500 82074 5947659991327 5944938283513 1000 = some (5953581754962,
  5951126943574) := by decide +kernel

theorem u_86 : chkStep 11327500 (10 ^ 6) 1 83075 = true := by decide +kernel

theorem w_87 : walk 11339466 83074 5953581754962 5951126943574 1000 = some (5959815687487,
  5956858525534) := by decide +kernel

theorem u_87 : chkStep 11339466 (10 ^ 6) 1 84075 = true := by decide +kernel

theorem w_88 : walk 11351289 84074 5959815687487 5956858525534 1000 = some (5965869140879,
  5962629104324) := by decide +kernel

theorem u_88 : chkStep 11351289 (10 ^ 6) 1 85075 = true := by decide +kernel

theorem w_89 : walk 11362975 85074 5965869140879 5962629104324 1000 = some (5971746416184,
  5968437685630) := by decide +kernel

theorem u_89 : chkStep 11362975 (10 ^ 6) 1 86075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
