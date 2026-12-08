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

theorem w496 : walk 13809306352456 991814 301615 301340 4718994234758327 4718730458670623 2000 =
  some (302226, 301943, 4719609661379461, 4719337816260984) := by
  decide +kernel

theorem c496 : Small.chkStep 13809306352456 1000000000000 1 (991814 + 2000 + 1) = true := by
  decide +kernel

theorem w497 : walk 13811316777184 993814 302226 301943 4719609661379461 4719337816260984 2000 =
  some (302826, 302560, 4720212790809193, 4719958028373761) := by
  decide +kernel

theorem c497 : Small.chkStep 13811316777184 1000000000000 1 (993814 + 2000 + 1) = true := by
  decide +kernel

theorem w498 : walk 13813323168213 995814 302826 302560 4720212790809193 4719958028373761 2000 =
  some (303408, 303189, 4720796652445712, 4720589036500952) := by
  decide +kernel

theorem c498 : Small.chkStep 13813323168213 1000000000000 1 (995814 + 2000 + 1) = true := by
  decide +kernel

theorem w499 : walk 13815325541696 997814 303408 303189 4720796652445712 4720589036500952 2000 =
  some (304014, 303803, 4721403368947304, 4721203765663205) := by
  decide +kernel

theorem c499 : Small.chkStep 13815325541696 1000000000000 1 (997814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
