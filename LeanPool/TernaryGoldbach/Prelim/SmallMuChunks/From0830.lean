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

theorem w830 : walk 14323420937349 1659814 504596 504460 4875419951712665 4875342910486361 2000 =
  some (505229, 505038, 4875801088512504, 4875690933426136) := by
  decide +kernel

theorem c830 : Small.chkStep 14323420937349 1000000000000 1 (1659814 + 2000 + 1) = true := by
  decide +kernel

theorem w831 : walk 14324623717118 1661814 505229 505038 4875801088512504 4875690933426136 2000 =
  some (505813, 505669, 4876152297281890, 4876070414983981) := by
  decide +kernel

theorem c831 : Small.chkStep 14324623717118 1000000000000 1 (1661814 + 2000 + 1) = true := by
  decide +kernel

theorem w832 : walk 14325825051945 1663814 505813 505669 4876152297281890 4876070414983981 2000 =
  some (506454, 506241, 4876537323775868, 4876413998907901) := by
  decide +kernel

theorem c832 : Small.chkStep 14325825051945 1000000000000 1 (1663814 + 2000 + 1) = true := by
  decide +kernel

theorem w833 : walk 14327024945298 1665814 506454 506241 4876537323775868 4876413998907901 2000 =
  some (507026, 506883, 4876880491394073, 4876799166283978) := by
  decide +kernel

theorem c833 : Small.chkStep 14327024945298 1000000000000 1 (1665814 + 2000 + 1) = true := by
  decide +kernel

theorem w834 : walk 14328223400633 1667814 507026 506883 4876880491394073 4876799166283978 2000 =
  some (507621, 507509, 4877237030867938, 4877174282219290) := by
  decide +kernel

theorem c834 : Small.chkStep 14328223400633 1000000000000 1 (1667814 + 2000 + 1) = true := by
  decide +kernel

theorem w835 : walk 14329420421392 1669814 507621 507509 4877237030867938 4877174282219290 2000 =
  some (508233, 508111, 4877603322706007, 4877534581505460) := by
  decide +kernel

theorem c835 : Small.chkStep 14329420421392 1000000000000 1 (1669814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
