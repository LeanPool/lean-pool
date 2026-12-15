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

theorem w760 : walk 14235414260244 1519814 461823 462116 4848494794514653 4848694472827535 2000 =
  some (462454, 462699, 4848909699532645, 4849077822713493) := by
  decide +kernel

theorem c760 : Small.chkStep 14235414260244 1000000000000 1 (1519814 + 2000 + 1) = true := by
  decide +kernel

theorem w761 : walk 14236727617604 1521814 462454 462699 4848909699532645 4849077822713493 2000 =
  some (463052, 463315, 4849302393435035, 4849482333307863) := by
  decide +kernel

theorem c761 : Small.chkStep 14236727617604 1000000000000 1 (1521814 + 2000 + 1) = true := by
  decide +kernel

theorem w762 : walk 14238039252318 1523814 463052 463315 4849302393435035 4849482333307863 2000 =
  some (463645, 463938, 4849691296151597, 4849890903330632) := by
  decide +kernel

theorem c762 : Small.chkStep 14238039252318 1000000000000 1 (1523814 + 2000 + 1) = true := by
  decide +kernel

theorem w763 : walk 14239349168900 1525814 463645 463938 4849691296151597 4849890903330632 2000 =
  some (464279, 464519, 4850106543904342, 4850271429831724) := by
  decide +kernel

theorem c763 : Small.chkStep 14239349168900 1000000000000 1 (1525814 + 2000 + 1) = true := by
  decide +kernel

theorem w764 : walk 14240657371845 1527814 464279 464519 4850106543904342 4850271429831724 2000 =
  some (464894, 465118, 4850508813440184, 4850663239867853) := by
  decide +kernel

theorem c764 : Small.chkStep 14240657371845 1000000000000 1 (1527814 + 2000 + 1) = true := by
  decide +kernel

theorem w765 : walk 14241963865630 1529814 464894 465118 4850508813440184 4850663239867853 2000 =
  some (465522, 465710, 4850919049398482, 4851049965799341) := by
  decide +kernel

theorem c765 : Small.chkStep 14241963865630 1000000000000 1 (1529814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
