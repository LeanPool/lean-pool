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

theorem w542 : walk 13897841416069 1083814 329569 329312 4745946115549095 4745702354260786 2000 =
  some (330187, 329911, 4746515806297977, 4746254515962187) := by
  decide +kernel

theorem c542 : Small.chkStep 13897841416069 1000000000000 1 (1083814 + 2000 + 1) = true := by
  decide +kernel

theorem w543 : walk 13899681656193 1085814 330187 329911 4746515806297977 4746254515962187 2000 =
  some (330803, 330513, 4747082598742447, 4746808430436900) := by
  decide +kernel

theorem c543 : Small.chkStep 13899681656193 1000000000000 1 (1085814 + 2000 + 1) = true := by
  decide +kernel

theorem w544 : walk 13901518516053 1087814 330803 330513 4747082598742447 4746808430436900 2000 =
  some (331399, 331131, 4747629983977740, 4747376019207015) := by
  decide +kernel

theorem c544 : Small.chkStep 13901518516053 1000000000000 1 (1087814 + 2000 + 1) = true := by
  decide +kernel

theorem w545 : walk 13903352008045 1089814 331399 331131 4747629983977740 4747376019207015 2000 =
  some (331983, 331765, 4748165382869194, 4747957218454771) := by
  decide +kernel

theorem c545 : Small.chkStep 13903352008045 1000000000000 1 (1089814 + 2000 + 1) = true := by
  decide +kernel

theorem w546 : walk 13905182144495 1091814 331983 331765 4748165382869194 4747957218454771 2000 =
  some (332569, 332392, 4748701617967755, 4748530960006914) := by
  decide +kernel

theorem c546 : Small.chkStep 13905182144495 1000000000000 1 (1091814 + 2000 + 1) = true := by
  decide +kernel

theorem w547 : walk 13907008937664 1093814 332569 332392 4748701617967755 4748530960006914 2000 =
  some (333155, 333021, 4749236865638596, 4749105487052067) := by
  decide +kernel

theorem c547 : Small.chkStep 13907008937664 1000000000000 1 (1093814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
