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

theorem w560 : walk 13930458468469 1119814 340405 340358 4755781712008249 4755728564248202 2000 =
  some (341012, 340964, 4756323276737045, 4756269247396179) := by
  decide +kernel

theorem c560 : Small.chkStep 13930458468469 1000000000000 1 (1119814 + 2000 + 1) = true := by
  decide +kernel

theorem w561 : walk 13932239706284 1121814 341012 340964 4756323276737045 4756269247396179 2000 =
  some (341615, 341579, 4756860324397397, 4756816972530507) := by
  decide +kernel

theorem c561 : Small.chkStep 13932239706284 1000000000000 1 (1121814 + 2000 + 1) = true := by
  decide +kernel

theorem w562 : walk 13934017776932 1123814 341615 341579 4756860324397397 4756816972530507 2000 =
  some (342235, 342168, 4757411520985748, 4757340620676596) := by
  decide +kernel

theorem c562 : Small.chkStep 13934017776932 1000000000000 1 (1123814 + 2000 + 1) = true := by
  decide +kernel

theorem w563 : walk 13935792691656 1125814 342235 342168 4757411520985748 4757340620676596 2000 =
  some (342836, 342784, 4757944883989761, 4757887291671923) := by
  decide +kernel

theorem c563 : Small.chkStep 13935792691656 1000000000000 1 (1125814 + 2000 + 1) = true := by
  decide +kernel

theorem w564 : walk 13937564461639 1127814 342836 342784 4757944883989761 4757887291671923 2000 =
  some (343442, 343393, 4758481745923273, 4758426780011602) := by
  decide +kernel

theorem c564 : Small.chkStep 13937564461639 1000000000000 1 (1127814 + 2000 + 1) = true := by
  decide +kernel

theorem w565 : walk 13939333098004 1129814 343442 343393 4758481745923273 4758426780011602 2000 =
  some (344045, 344009, 4759014992872253, 4758971516820323) := by
  decide +kernel

theorem c565 : Small.chkStep 13939333098004 1000000000000 1 (1129814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
