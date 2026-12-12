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

theorem w642 : walk 14066903317330 1283814 390155 390307 4797241638823433 4797354269413752 2000 =
  some (390732, 390946, 4797690728709582, 4797851618386540) := by
  decide +kernel

theorem c642 : Small.chkStep 14066903317330 1000000000000 1 (1283814 + 2000 + 1) = true := by
  decide +kernel

theorem w643 : walk 14068457542609 1285814 390732 390946 4797690728709582 4797851618386540 2000 =
  some (391344, 391549, 4798166323129221, 4798320216565206) := by
  decide +kernel

theorem c643 : Small.chkStep 14068457542609 1000000000000 1 (1285814 + 2000 + 1) = true := by
  decide +kernel

theorem w644 : walk 14070009356020 1287814 391344 391549 4798166323129221 4798320216565206 2000 =
  some (391967, 392137, 4798649711145540, 4798776453321256) := by
  decide +kernel

theorem c644 : Small.chkStep 14070009356020 1000000000000 1 (1287814 + 2000 + 1) = true := by
  decide +kernel

theorem w645 : walk 14071558765037 1289814 391967 392137 4798649711145540 4798776453321256 2000 =
  some (392581, 392744, 4799125376716919, 4799246701810649) := by
  decide +kernel

theorem c645 : Small.chkStep 14071558765037 1000000000000 1 (1289814 + 2000 + 1) = true := by
  decide +kernel

theorem w646 : walk 14073105777099 1291814 392581 392744 4799125376716919 4799246701810649 2000 =
  some (393192, 393352, 4799597981226150, 4799717000501325) := by
  decide +kernel

theorem c646 : Small.chkStep 14073105777099 1000000000000 1 (1291814 + 2000 + 1) = true := by
  decide +kernel

theorem w647 : walk 14074650399611 1293814 393192 393352 4799597981226150 4799717000501325 2000 =
  some (393813, 393942, 4800077594769234, 4800172655948554) := by
  decide +kernel

theorem c647 : Small.chkStep 14074650399611 1000000000000 1 (1293814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
