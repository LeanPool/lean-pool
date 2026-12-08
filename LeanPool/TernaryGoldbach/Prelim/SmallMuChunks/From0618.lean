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

theorem w618 : walk 14028858287308 1235814 375671 375611 4785743852055406 4785687202163697 2000 =
  some (376286, 376217, 4786241100886147, 4786177165395628) := by
  decide +kernel

theorem c618 : Small.chkStep 14028858287308 1000000000000 1 (1235814 + 2000 + 1) = true := by
  decide +kernel

theorem w619 : walk 14030472733722 1237814 376286 376217 4786241100886147 4786177165395628 2000 =
  some (376873, 376846, 4786714947768040, 4786684904478723) := by
  decide +kernel

theorem c619 : Small.chkStep 14030472733722 1000000000000 1 (1237814 + 2000 + 1) = true := by
  decide +kernel

theorem w620 : walk 14032084577899 1239814 376873 376846 4786714947768040 4786684904478723 2000 =
  some (377490, 377443, 4787212201034849, 4787166041433443) := by
  decide +kernel

theorem c620 : Small.chkStep 14032084577899 1000000000000 1 (1239814 + 2000 + 1) = true := by
  decide +kernel

theorem w621 : walk 14033693828216 1241814 377490 377443 4787212201034849 4787166041433443 2000 =
  some (378096, 378053, 4787699811312564, 4787656855323572) := by
  decide +kernel

theorem c621 : Small.chkStep 14033693828216 1000000000000 1 (1241814 + 2000 + 1) = true := by
  decide +kernel

theorem w622 : walk 14035300493005 1243814 378096 378053 4787699811312564 4787656855323572 2000 =
  some (378706, 378656, 4788189844923366, 4788141266082069) := by
  decide +kernel

theorem c622 : Small.chkStep 14035300493005 1000000000000 1 (1243814 + 2000 + 1) = true := by
  decide +kernel

theorem w623 : walk 14036904580563 1245814 378706 378656 4788189844923366 4788141266082069 2000 =
  some (379284, 379293, 4788653422028746, 4788652173630979) := by
  decide +kernel

theorem c623 : Small.chkStep 14036904580563 1000000000000 1 (1245814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
