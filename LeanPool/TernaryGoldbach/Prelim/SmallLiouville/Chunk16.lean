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

theorem w_96 : walk 11441162 92074 6004638452077 6002930478434 1000 = some (6009877385589,
  6008493760183) := by decide +kernel

theorem u_96 : chkStep 11441162 (10 ^ 6) 1 93075 = true := by decide +kernel

theorem w_97 : walk 11451849 93074 6009877385589 6008493760183 1000 = some (6015060107078,
  6013997812007) := by decide +kernel

theorem u_97 : chkStep 11451849 (10 ^ 6) 1 94075 = true := by decide +kernel

theorem w_98 : walk 11462422 94074 6015060107078 6013997812007 1000 = some (6020219702028,
  6019411989793) := by decide +kernel

theorem u_98 : chkStep 11462422 (10 ^ 6) 1 95075 = true := by decide +kernel

theorem w_99 : walk 11472885 95074 6020219702028 6019411989793 1000 = some (6025273064415,
  6024821764304) := by decide +kernel

theorem u_99 : chkStep 11472885 (10 ^ 6) 1 96075 = true := by decide +kernel

theorem w_100 : walk 11483240 96074 6025273064415 6024821764304 1000 = some (6030377601779,
  6030072019208) := by decide +kernel

theorem u_100 : chkStep 11483240 (10 ^ 6) 1 97075 = true := by decide +kernel

theorem w_101 : walk 11493489 97074 6030377601779 6030072019208 1000 = some (6035748635692,
  6034949653808) := by decide +kernel

theorem u_101 : chkStep 11493489 (10 ^ 6) 1 98075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
