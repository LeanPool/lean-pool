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

theorem w_12 : walk 9113280 8074 4792201999036 4781479889320 1000 = some (4850174940652,
  4840264281625) := by decide +kernel

theorem u_12 : chkStep 9113280 (10 ^ 6) 1 9075 = true := by decide +kernel

theorem w_13 : walk 9217813 9074 4850174940652 4840264281625 1000 = some (4899928051489,
  4895050366783) := by decide +kernel

theorem u_13 : chkStep 9217813 (10 ^ 6) 1 10075 = true := by decide +kernel

theorem w_14 : walk 9312447 10074 4899928051489 4895050366783 1000 = some (4947131367342,
  4942484739746) := by decide +kernel

theorem u_14 : chkStep 9312447 (10 ^ 6) 1 11075 = true := by decide +kernel

theorem w_15 : walk 9398893 11074 4947131367342 4942484739746 1000 = some (4991736503101,
  4984330226063) := by decide +kernel

theorem u_15 : chkStep 9398893 (10 ^ 6) 1 12075 = true := by decide +kernel

theorem w_16 : walk 9478458 12074 4991736503101 4984330226063 1000 = some (5031701251877,
  5023933454246) := by decide +kernel

theorem u_16 : chkStep 9478458 (10 ^ 6) 1 13075 = true := by decide +kernel

theorem w_17 : walk 9552156 13074 5031701251877 5023933454246 1000 = some (5068690747338,
  5060644839353) := by decide +kernel

theorem u_17 : chkStep 9552156 (10 ^ 6) 1 14075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
