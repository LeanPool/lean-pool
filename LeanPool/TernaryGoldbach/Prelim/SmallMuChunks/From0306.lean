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

theorem w306 : walk 13327448859558 611814 185873 186073 4571849631137309 4572186576326245 2000 =
  some (186477, 186686, 4572835228807605, 4573186885280493) := by
  decide +kernel

theorem c306 : Small.chkStep 13327448859558 1000000000000 1 (611814 + 2000 + 1) = true := by
  decide +kernel

theorem w307 : walk 13330701873495 613814 186477 186686 4572835228807605 4573186885280493 2000 =
  some (187082, 187294, 4573819265612256, 4574175802099028) := by
  decide +kernel

theorem c307 : Small.chkStep 13330701873495 1000000000000 1 (613814 + 2000 + 1) = true := by
  decide +kernel

theorem w308 : walk 13333944339635 615814 187082 187294 4573819265612256 4574175802099028 2000 =
  some (187668, 187926, 4574769331570040, 4575200405479503) := by
  decide +kernel

theorem c308 : Small.chkStep 13333944339635 1000000000000 1 (615814 + 2000 + 1) = true := by
  decide +kernel

theorem w309 : walk 13337176326159 617814 187668 187926 4574769331570040 4575200405479503 2000 =
  some (188309, 188505, 4575805183526702, 4576136065513056) := by
  decide +kernel

theorem c309 : Small.chkStep 13337176326159 1000000000000 1 (617814 + 2000 + 1) = true := by
  decide +kernel

theorem w310 : walk 13340397900589 619814 188309 188505 4575805183526702 4576136065513056 2000 =
  some (188922, 189105, 4576792536028080, 4577102592511971) := by
  decide +kernel

theorem c310 : Small.chkStep 13340397900589 1000000000000 1 (619814 + 2000 + 1) = true := by
  decide +kernel

theorem w311 : walk 13343609129797 621814 188922 189105 4576792536028080 4577102592511971 2000 =
  some (189546, 189695, 4577794449436837, 4578049904470286) := by
  decide +kernel

theorem c311 : Small.chkStep 13343609129797 1000000000000 1 (621814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
