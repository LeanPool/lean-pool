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

theorem w1066 : walk 14573422016248 2131814 647779 648212 4951350222383829 4951554087876359 2000 =
  some (648369, 648836, 4951626848336863, 4951846661850445) := by
  decide +kernel

theorem c1066 : Small.chkStep 14573422016248 1000000000000 1 (2131814 + 2000 + 1) = true := by
  decide +kernel

theorem w1067 : walk 14574358865646 2133814 648369 648836 4951626848336863 4951846661850445 2000 =
  some (649012, 649411, 4951928045992035, 4952116004778455) := by
  decide +kernel

theorem c1067 : Small.chkStep 14574358865646 1000000000000 1 (2133814 + 2000 + 1) = true := by
  decide +kernel

theorem w1068 : walk 14575294838178 2135814 649012 649411 4951928045992035 4952116004778455 2000 =
  some (649637, 650004, 4952220531973968, 4952393524645824) := by
  decide +kernel

theorem c1068 : Small.chkStep 14575294838178 1000000000000 1 (2135814 + 2000 + 1) = true := by
  decide +kernel

theorem w1069 : walk 14576229935484 2137814 649637 650004 4952220531973968 4952393524645824 2000 =
  some (650240, 650618, 4952502463659807, 4952680599984834) := by
  decide +kernel

theorem c1069 : Small.chkStep 14576229935484 1000000000000 1 (2137814 + 2000 + 1) = true := by
  decide +kernel

theorem w1070 : walk 14577164159201 2139814 650240 650618 4952502463659807 4952680599984834 2000 =
  some (650858, 651219, 4952791141810258, 4952961331401476) := by
  decide +kernel

theorem c1070 : Small.chkStep 14577164159201 1000000000000 1 (2139814 + 2000 + 1) = true := by
  decide +kernel

theorem w1071 : walk 14578097510958 2141814 650858 651219 4952791141810258 4952961331401476 2000 =
  some (651445, 651843, 4953065078764468, 4953252539067531) := by
  decide +kernel

theorem c1071 : Small.chkStep 14578097510958 1000000000000 1 (2141814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
