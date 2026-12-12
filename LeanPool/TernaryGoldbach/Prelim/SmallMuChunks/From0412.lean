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

theorem w412 : walk 13624126057239 823814 250321 250496 4662347071460110 4662544973106636 2000 =
  some (250908, 251130, 4663058759496279, 4663313617662618) := by
  decide +kernel

theorem c412 : Small.chkStep 13624126057239 1000000000000 1 (823814 + 2000 + 1) = true := by
  decide +kernel

theorem w413 : walk 13626544979217 825814 250908 251130 4663058759496279 4663313617662618 2000 =
  some (251520, 251733, 4663798938233663, 4664042932009674) := by
  decide +kernel

theorem c413 : Small.chkStep 13626544979217 1000000000000 1 (825814 + 2000 + 1) = true := by
  decide +kernel

theorem w414 : walk 13628958064128 827814 251520 251733 4663798938233663 4664042932009674 2000 =
  some (252155, 252315, 4664565092334138, 4664745138978125) := by
  decide +kernel

theorem c414 : Small.chkStep 13628958064128 1000000000000 1 (827814 + 2000 + 1) = true := by
  decide +kernel

theorem w415 : walk 13631365340075 829814 252155 252315 4664565092334138 4664745138978125 2000 =
  some (252755, 252928, 4665287290385064, 4665482955152651) := by
  decide +kernel

theorem c415 : Small.chkStep 13631365340075 1000000000000 1 (829814 + 2000 + 1) = true := by
  decide +kernel

theorem w416 : walk 13633766834959 831814 252755 252928 4665287290385064 4665482955152651 2000 =
  some (253346, 253556, 4665996927027602, 4666237033688775) := by
  decide +kernel

theorem c416 : Small.chkStep 13633766834959 1000000000000 1 (831814 + 2000 + 1) = true := by
  decide +kernel

theorem w417 : walk 13636162576478 833814 253346 253556 4665996927027602 4666237033688775 2000 =
  some (253977, 254145, 4666752790081529, 4666942573283574) := by
  decide +kernel

theorem c417 : Small.chkStep 13636162576478 1000000000000 1 (833814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
