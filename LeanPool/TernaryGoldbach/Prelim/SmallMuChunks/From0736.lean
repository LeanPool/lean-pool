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

theorem w736 : walk 14203364835855 1471814 447379 447382 4838838622980236 4838842594053236 2000 =
  some (447954, 448027, 4839229034483370, 4839280528715663) := by
  decide +kernel

theorem c736 : Small.chkStep 14203364835855 1000000000000 1 (1471814 + 2000 + 1) = true := by
  decide +kernel

theorem w737 : walk 14204720938353 1473814 447954 448027 4839229034483370 4839280528715663 2000 =
  some (448581, 448616, 4839654169334841, 4839679902443421) := by
  decide +kernel

theorem c737 : Small.chkStep 14204720938353 1000000000000 1 (1473814 + 2000 + 1) = true := by
  decide +kernel

theorem w738 : walk 14206075204328 1475814 448581 448616 4839654169334841 4839679902443421 2000 =
  some (449164, 449243, 4840048944834868, 4840104457147940) := by
  decide +kernel

theorem c738 : Small.chkStep 14206075204328 1000000000000 1 (1475814 + 2000 + 1) = true := by
  decide +kernel

theorem w739 : walk 14207427638747 1477814 449164 449243 4840048944834868 4840104457147940 2000 =
  some (449776, 449847, 4840462790860056, 4840512889652453) := by
  decide +kernel

theorem c739 : Small.chkStep 14207427638747 1000000000000 1 (1477814 + 2000 + 1) = true := by
  decide +kernel

theorem w740 : walk 14208778246557 1479814 449776 449847 4840462790860056 4840512889652453 2000 =
  some (450358, 450476, 4840855814692856, 4840937660671784) := by
  decide +kernel

theorem c740 : Small.chkStep 14208778246557 1000000000000 1 (1479814 + 2000 + 1) = true := by
  decide +kernel

theorem w741 : walk 14210127032685 1481814 450358 450476 4840855814692856 4840937660671784 2000 =
  some (450964, 451090, 4841264495259819, 4841351738935532) := by
  decide +kernel

theorem c741 : Small.chkStep 14210127032685 1000000000000 1 (1481814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
