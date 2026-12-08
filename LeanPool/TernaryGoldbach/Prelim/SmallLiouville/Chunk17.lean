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

theorem w_102 : walk 11503633 98074 6035748635692 6034949653808 1000 = some (6040992946174,
  6039850041265) := by decide +kernel

theorem u_102 : chkStep 11503633 (10 ^ 6) 1 99075 = true := by decide +kernel

theorem w_103 : walk 11512936 99074 6040992946174 6039850041265 926 = some (6045774596579,
  6044371484002) := by decide +kernel

theorem u_103 : chkStep 11512936 (10 ^ 6) 1 100001 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
