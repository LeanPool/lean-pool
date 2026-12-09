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

theorem w778 : walk 14258794757205 1555814 472865 472960 4855675576326607 4855746159121843 2000 =
  some (473493, 473546, 4856078964651662, 4856122568321652) := by
  decide +kernel

theorem c778 : Small.chkStep 14258794757205 1000000000000 1 (1555814 + 2000 + 1) = true := by
  decide +kernel

theorem w779 : walk 14260077783269 1557814 473493 473546 4856078964651662 4856122568321652 2000 =
  some (474102, 474150, 4856469647579099, 4856510040098550) := by
  decide +kernel

theorem c779 : Small.chkStep 14260077783269 1000000000000 1 (1557814 + 2000 + 1) = true := by
  decide +kernel

theorem w780 : walk 14261359165287 1559814 474102 474150 4856469647579099 4856510040098550 2000 =
  some (474721, 474748, 4856866228097232, 4856893180584753) := by
  decide +kernel

theorem c780 : Small.chkStep 14261359165287 1000000000000 1 (1559814 + 2000 + 1) = true := by
  decide +kernel

theorem w781 : walk 14262638907466 1561814 474721 474748 4856866228097232 4856893180584753 2000 =
  some (475344, 475340, 4857264870486249, 4857271981848379) := by
  decide +kernel

theorem c781 : Small.chkStep 14262638907466 1000000000000 1 (1561814 + 2000 + 1) = true := by
  decide +kernel

theorem w782 : walk 14263917013997 1563814 475344 475340 4857264870486249 4857271981848379 2000 =
  some (475945, 475959, 4857648944869481, 4857667552407626) := by
  decide +kernel

theorem c782 : Small.chkStep 14263917013997 1000000000000 1 (1563814 + 2000 + 1) = true := by
  decide +kernel

theorem w783 : walk 14265193489058 1565814 475945 475959 4857648944869481 4857667552407626 2000 =
  some (476560, 476564, 4858041454916325, 4858053692557715) := by
  decide +kernel

theorem c783 : Small.chkStep 14265193489058 1000000000000 1 (1565814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
