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

theorem w948 : walk 14456213783199 1895814 576301 576229 4915818259453441 4915765501595639 2000 =
  some (576892, 576861, 4916129831939486, 4916098694717116) := by
  decide +kernel

theorem c948 : Small.chkStep 14456213783199 1000000000000 1 (1895814 + 2000 + 1) = true := by
  decide +kernel

theorem w949 : walk 14457267071795 1897814 576892 576861 4916129831939486 4916098694717116 2000 =
  some (577487, 577481, 4916443185167073, 4916425213419303) := by
  decide +kernel

theorem c949 : Small.chkStep 14457267071795 1000000000000 1 (1897814 + 2000 + 1) = true := by
  decide +kernel

theorem w950 : walk 14458319252141 1899814 577487 577481 4916443185167073 4916425213419303 2000 =
  some (578092, 578088, 4916761468735759, 4916744550697000) := by
  decide +kernel

theorem c950 : Small.chkStep 14458319252141 1000000000000 1 (1899814 + 2000 + 1) = true := by
  decide +kernel

theorem w951 : walk 14459370326567 1901814 578092 578088 4916761468735759 4916744550697000 2000 =
  some (578707, 578687, 4917084675409857, 4917059345944870) := by
  decide +kernel

theorem c951 : Small.chkStep 14459370326567 1000000000000 1 (1901814 + 2000 + 1) = true := by
  decide +kernel

theorem w952 : walk 14460420297395 1903814 578707 578687 4917084675409857 4917059345944870 2000 =
  some (579314, 579295, 4917403344522015, 4917378534059688) := by
  decide +kernel

theorem c952 : Small.chkStep 14460420297395 1000000000000 1 (1903814 + 2000 + 1) = true := by
  decide +kernel

theorem w953 : walk 14461469166941 1905814 579314 579295 4917403344522015 4917378534059688 2000 =
  some (579934, 579890, 4917728499257725, 4917690567912691) := by
  decide +kernel

theorem c953 : Small.chkStep 14461469166941 1000000000000 1 (1905814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
