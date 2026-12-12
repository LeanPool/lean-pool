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

theorem w_6 : walk 8031061 2074 4116684851431 4098006261995 1000 = some (4309788996379,
  4298324236915) := by decide +kernel

theorem u_6 : chkStep 8031061 (10 ^ 6) 1 3075 = true := by decide +kernel

theorem w_7 : walk 8312627 3074 4309788996379 4298324236915 1000 = some (4448958589432,
  4440760394837) := by decide +kernel

theorem u_7 : chkStep 8312627 (10 ^ 6) 1 4075 = true := by decide +kernel

theorem w_8 : walk 8532083 4074 4448958589432 4440760394837 1000 = some (4559288245479,
  4549910695545) := by decide +kernel

theorem u_8 : chkStep 8532083 (10 ^ 6) 1 5075 = true := by decide +kernel

theorem w_9 : walk 8711938 5074 4559288245479 4549910695545 1000 = some (4649112566764,
  4639958056690) := by decide +kernel

theorem u_9 : chkStep 8711938 (10 ^ 6) 1 6075 = true := by decide +kernel

theorem w_10 : walk 8864324 6074 4649112566764 4639958056690 1000 = some (4722345730546,
  4719121980452) := by decide +kernel

theorem u_10 : chkStep 8864324 (10 ^ 6) 1 7075 = true := by decide +kernel

theorem w_11 : walk 8996529 7074 4722345730546 4719121980452 1000 = some (4792201999036,
  4781479889320) := by decide +kernel

theorem u_11 : chkStep 8996529 (10 ^ 6) 1 8075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
