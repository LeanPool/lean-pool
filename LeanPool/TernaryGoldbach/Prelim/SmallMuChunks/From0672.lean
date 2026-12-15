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

theorem w672 : walk 14112510336281 1343814 408400 408537 4811131724129437 4811231617138666 2000 =
  some (409022, 409131, 4811594250014592, 4811673305795666) := by
  decide +kernel

theorem c672 : Small.chkStep 14112510336281 1000000000000 1 (1343814 + 2000 + 1) = true := by
  decide +kernel

theorem w673 : walk 14113995321500 1345814 409022 409131 4811594250014592 4811673305795666 2000 =
  some (409641, 409729, 4812053857633714, 4812117311216571) := by
  decide +kernel

theorem c673 : Small.chkStep 14113995321500 1000000000000 1 (1345814 + 2000 + 1) = true := by
  decide +kernel

theorem w674 : walk 14115478104807 1347814 409641 409729 4812053857633714 4812117311216571 2000 =
  some (410271, 410314, 4812520934843164, 4812551025940352) := by
  decide +kernel

theorem c674 : Small.chkStep 14115478104807 1000000000000 1 (1347814 + 2000 + 1) = true := by
  decide +kernel

theorem w675 : walk 14116958692722 1349814 410271 410314 4812520934843164 4812551025940352 2000 =
  some (410890, 410912, 4812979177882834, 4812993722184092) := by
  decide +kernel

theorem c675 : Small.chkStep 14116958692722 1000000000000 1 (1349814 + 2000 + 1) = true := by
  decide +kernel

theorem w676 : walk 14118437091738 1351814 410890 410912 4812979177882834 4812993722184092 2000 =
  some (411502, 411518, 4813431572921542, 4813441671411998) := by
  decide +kernel

theorem c676 : Small.chkStep 14118437091738 1000000000000 1 (1351814 + 2000 + 1) = true := by
  decide +kernel

theorem w677 : walk 14119913308316 1353814 411502 411518 4813431572921542 4813441671411998 2000 =
  some (412102, 412125, 4813874446006124, 4813889693299585) := by
  decide +kernel

theorem c677 : Small.chkStep 14119913308316 1000000000000 1 (1353814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
