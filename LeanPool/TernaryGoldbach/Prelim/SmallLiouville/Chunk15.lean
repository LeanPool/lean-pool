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

theorem w_90 : walk 11374526 86074 5971746416184 5968437685630 1000 = some (5977255519983,
  5974479455076) := by decide +kernel

theorem u_90 : chkStep 11374526 (10 ^ 6) 1 87075 = true := by decide +kernel

theorem w_91 : walk 11385945 87074 5977255519983 5974479455076 1000 = some (5982827797396,
  5980326150329) := by decide +kernel

theorem u_91 : chkStep 11385945 (10 ^ 6) 1 88075 = true := by decide +kernel

theorem w_92 : walk 11397235 88074 5982827797396 5980326150329 1000 = some (5988314702858,
  5986129295383) := by decide +kernel

theorem u_92 : chkStep 11397235 (10 ^ 6) 1 89075 = true := by decide +kernel

theorem w_93 : walk 11408399 89074 5988314702858 5986129295383 1000 = some (5993941043243,
  5991666961955) := by decide +kernel

theorem u_93 : chkStep 11408399 (10 ^ 6) 1 90075 = true := by decide +kernel

theorem w_94 : walk 11419440 90074 5993941043243 5991666961955 1000 = some (5999527634157,
  5997121117787) := by decide +kernel

theorem u_94 : chkStep 11419440 (10 ^ 6) 1 91075 = true := by decide +kernel

theorem w_95 : walk 11430360 91074 5999527634157 5997121117787 1000 = some (6004638452077,
  6002930478434) := by decide +kernel

theorem u_95 : chkStep 11430360 (10 ^ 6) 1 92075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
