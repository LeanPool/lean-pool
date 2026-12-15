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

theorem w296 : walk 13294323102785 591814 179823 179953 4561797217905915 4562015170981964 2000 =
  some (180410, 180581, 4562787421399298, 4563074515013433) := by
  decide +kernel

theorem c296 : Small.chkStep 13294323102785 1000000000000 1 (591814 + 2000 + 1) = true := by
  decide +kernel

theorem w297 : walk 13297685495939 593814 180410 180581 4562787421399298 4563074515013433 2000 =
  some (180997, 181214, 4563774260111199, 4564138720722199) := by
  decide +kernel

theorem c297 : Small.chkStep 13297685495939 1000000000000 1 (593814 + 2000 + 1) = true := by
  decide +kernel

theorem w298 : walk 13301036621282 595814 180997 181214 4563774260111199 4564138720722199 2000 =
  some (181590, 181835, 4564767916262094, 4565179202836202) := by
  decide +kernel

theorem c298 : Small.chkStep 13301036621282 1000000000000 1 (595814 + 2000 + 1) = true := by
  decide +kernel

theorem w299 : walk 13304376554082 597814 181590 181835 4564767916262094 4565179202836202 2000 =
  some (182208, 182432, 4565799943880511, 4566176188133005) := by
  decide +kernel

theorem c299 : Small.chkStep 13304376554082 1000000000000 1 (597814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
