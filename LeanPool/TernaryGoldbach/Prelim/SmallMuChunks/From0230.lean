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

theorem w230 : walk 13042919657730 459814 139841 139686 4485363331150332 4485019251352658 2000 =
  some (140478, 140270, 4486745719361652, 4486286510093091) := by
  decide +kernel

theorem c230 : Small.chkStep 13042919657730 1000000000000 1 (459814 + 2000 + 1) = true := by
  decide +kernel

theorem w231 : walk 13047241045568 461814 140478 140270 4486745719361652 4486286510093091 2000 =
  some (141092, 140871, 4488072405223070, 4487585051339873) := by
  decide +kernel

theorem c231 : Small.chkStep 13047241045568 1000000000000 1 (461814 + 2000 + 1) = true := by
  decide +kernel

theorem w232 : walk 13051543839337 463814 141092 140871 4488072405223070 4487585051339873 2000 =
  some (141683, 141499, 4489343838444157, 4488936150254995) := by
  decide +kernel

theorem c232 : Small.chkStep 13051543839337 1000000000000 1 (463814 + 2000 + 1) = true := by
  decide +kernel

theorem w233 : walk 13055828198364 465814 141683 141499 4489343838444157 4488936150254995 2000 =
  some (142270, 142123, 4490601315859416, 4490272847987038) := by
  decide +kernel

theorem c233 : Small.chkStep 13055828198364 1000000000000 1 (465814 + 2000 + 1) = true := by
  decide +kernel

theorem w234 : walk 13060094279939 467814 142270 142123 4490601315859416 4490272847987038 2000 =
  some (142866, 142748, 4491872607944384, 4491606000320174) := by
  decide +kernel

theorem c234 : Small.chkStep 13060094279939 1000000000000 1 (467814 + 2000 + 1) = true := by
  decide +kernel

theorem w235 : walk 13064342239344 469814 142866 142748 4491872607944384 4491606000320174 2000 =
  some (143464, 143369, 4493142758416755, 4492924973888753) := by
  decide +kernel

theorem c235 : Small.chkStep 13064342239344 1000000000000 1 (469814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
