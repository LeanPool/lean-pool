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

theorem w396 : walk 13584605716363 791814 240695 240673 4650429180686728 4650383656400492 2000 =
  some (241292, 241290, 4651182198977694, 4651161886073708) := by
  decide +kernel

theorem c396 : Small.chkStep 13584605716363 1000000000000 1 (791814 + 2000 + 1) = true := by
  decide +kernel

theorem w397 : walk 13587122026518 793814 241292 241290 4651182198977694 4651161886073708 2000 =
  some (241876, 241924, 4651916953067721, 4651959563521971) := by
  decide +kernel

theorem c397 : Small.chkStep 13587122026518 1000000000000 1 (793814 + 2000 + 1) = true := by
  decide +kernel

theorem w398 : walk 13589632020745 795814 241876 241924 4651916953067721 4651959563521971 2000 =
  some (242469, 242543, 4652661172028179, 4652736397130573) := by
  decide +kernel

theorem c398 : Small.chkStep 13589632020745 1000000000000 1 (795814 + 2000 + 1) = true := by
  decide +kernel

theorem w399 : walk 13592135730671 797814 242469 242543 4652661172028179 4652736397130573 2000 =
  some (243099, 243127, 4653449848318071, 4653467474626568) := by
  decide +kernel

theorem c399 : Small.chkStep 13592135730671 1000000000000 1 (797814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
