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

theorem w_54 : walk 10841051 50074 5701367450486 5697115365300 1000 = some (5711410204514,
  5706846065421) := by decide +kernel

theorem u_54 : chkStep 10841051 (10 ^ 6) 1 51075 = true := by decide +kernel

theorem w_55 : walk 10860441 51074 5711410204514 5706846065421 1000 = some (5720720127124,
  5716926176744) := by decide +kernel

theorem u_55 : chkStep 10860441 (10 ^ 6) 1 52075 = true := by decide +kernel

theorem w_56 : walk 10879462 52074 5720720127124 5716926176744 1000 = some (5729984623961,
  5726682880766) := by decide +kernel

theorem u_56 : chkStep 10879462 (10 ^ 6) 1 53075 = true := by decide +kernel

theorem w_57 : walk 10898128 53074 5729984623961 5726682880766 1000 = some (5739372858950,
  5735960783758) := by decide +kernel

theorem u_57 : chkStep 10898128 (10 ^ 6) 1 54075 = true := by decide +kernel

theorem w_58 : walk 10916452 54074 5739372858950 5735960783758 1000 = some (5748627751702,
  5745029979237) := by decide +kernel

theorem u_58 : chkStep 10916452 (10 ^ 6) 1 55075 = true := by decide +kernel

theorem w_59 : walk 10934446 55074 5748627751702 5745029979237 1000 = some (5757553236946,
  5754098843115) := by decide +kernel

theorem u_59 : chkStep 10934446 (10 ^ 6) 1 56075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
