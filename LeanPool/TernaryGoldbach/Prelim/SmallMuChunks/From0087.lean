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

theorem w87 : walk 12077187585528 173814 52879 52788 4189752774401122 4189232951642133 2000 = some
  (53493, 53389, 4193264707338324, 4192671205962140) := by
  decide +kernel

theorem c87 : Small.chkStep 12077187585528 1000000000000 1 (173814 + 2000 + 1) = true := by
  decide +kernel

theorem w88 : walk 12088498963661 175814 53493 53389 4193264707338324 4192671205962140 2000 = some
  (54084, 54014, 4196606445108323, 4196206690105347) := by
  decide +kernel

theorem c88 : Small.chkStep 12088498963661 1000000000000 1 (175814 + 2000 + 1) = true := by
  decide +kernel

theorem w89 : walk 12099683824271 177814 54084 54014 4196606445108323 4196206690105347 2000 = some
  (54680, 54632, 4199940093947098, 4199662251031238) := by
  decide +kernel

theorem c89 : Small.chkStep 12099683824271 1000000000000 1 (177814 + 2000 + 1) = true := by
  decide +kernel

theorem w90 : walk 12110744966275 179814 54680 54632 4199940093947098 4199662251031238 2000 = some
  (55293, 55238, 4203330698219230, 4203013378704583) := by
  decide +kernel

theorem c90 : Small.chkStep 12110744966275 1000000000000 1 (179814 + 2000 + 1) = true := by
  decide +kernel

theorem w91 : walk 12121685096723 181814 55293 55238 4203330698219230 4203013378704583 2000 = some
  (55888, 55856, 4206585602689572, 4206393797694355) := by
  decide +kernel

theorem c91 : Small.chkStep 12121685096723 1000000000000 1 (181814 + 2000 + 1) = true := by
  decide +kernel

theorem w92 : walk 12132506834776 183814 55888 55856 4206585602689572 4206393797694355 2000 = some
  (56498, 56471, 4209886634684339, 4209721228698341) := by
  decide +kernel

theorem c92 : Small.chkStep 12132506834776 1000000000000 1 (183814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
