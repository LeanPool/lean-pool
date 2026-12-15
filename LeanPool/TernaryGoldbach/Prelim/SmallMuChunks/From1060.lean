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

theorem w1060 : walk 14567782413273 2119814 644145 644551 4949640747966864 4949831928829723 2000 =
  some (644774, 645138, 4949937332837941, 4950108708242227) := by
  decide +kernel

theorem c1060 : Small.chkStep 14567782413273 1000000000000 1 (2119814 + 2000 + 1) = true := by
  decide +kernel

theorem w1061 : walk 14568724558560 2121814 644774 645138 4949937332837941 4950108708242227 2000 =
  some (645358, 645769, 4950212435259412, 4950405959085973) := by
  decide +kernel

theorem c1061 : Small.chkStep 14568724558560 1000000000000 1 (2121814 + 2000 + 1) = true := by
  decide +kernel

theorem w1062 : walk 14569665817045 2123814 645358 645769 4950212435259412 4950405959085973 2000 =
  some (645957, 646391, 4950494342989151, 4950698689372146) := by
  decide +kernel

theorem c1062 : Small.chkStep 14569665817045 1000000000000 1 (2123814 + 2000 + 1) = true := by
  decide +kernel

theorem w1063 : walk 14570606190395 2125814 645957 646391 4950494342989151 4950698689372146 2000 =
  some (646573, 646983, 4950783976210841, 4950977041625181) := by
  decide +kernel

theorem c1063 : Small.chkStep 14570606190395 1000000000000 1 (2125814 + 2000 + 1) = true := by
  decide +kernel

theorem w1064 : walk 14571545680275 2127814 646573 646983 4950783976210841 4950977041625181 2000 =
  some (647174, 647598, 4951066293536075, 4951265935137372) := by
  decide +kernel

theorem c1064 : Small.chkStep 14571545680275 1000000000000 1 (2127814 + 2000 + 1) = true := by
  decide +kernel

theorem w1065 : walk 14572484288341 2129814 647174 647598 4951066293536075 4951265935137372 2000 =
  some (647779, 648212, 4951350222383829, 4951554087876359) := by
  decide +kernel

theorem c1065 : Small.chkStep 14572484288341 1000000000000 1 (2129814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
