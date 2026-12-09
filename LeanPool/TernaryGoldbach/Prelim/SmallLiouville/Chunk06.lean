/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallLiouville.Checker

/-!
# Kernel replay of a segment of the Liouville certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim.Small (chkStep)

theorem w_36 : walk 10406534 32074 5479680107524 5473352142636 1000 = some (5494294775455,
  5489438745023) := by decide +kernel

theorem u_36 : chkStep 10406534 (10 ^ 6) 1 33075 = true := by decide +kernel

theorem w_37 : walk 10436320 33074 5494294775455 5489438745023 1000 = some (5508974644352,
  5504545586863) := by decide +kernel

theorem u_37 : chkStep 10436320 (10 ^ 6) 1 34075 = true := by decide +kernel

theorem w_38 : walk 10465245 34074 5508974644352 5504545586863 1000 = some (5523462350542,
  5518982946937) := by decide +kernel

theorem u_38 : chkStep 10465245 (10 ^ 6) 1 35075 = true := by decide +kernel

theorem w_39 : walk 10493356 35074 5523462350542 5518982946937 1000 = some (5537149188953,
  5533407981859) := by decide +kernel

theorem u_39 : chkStep 10493356 (10 ^ 6) 1 36075 = true := by decide +kernel

theorem w_40 : walk 10520699 36074 5537149188953 5533407981859 1000 = some (5550606590439,
  5547293737069) := by decide +kernel

theorem u_40 : chkStep 10520699 (10 ^ 6) 1 37075 = true := by decide +kernel

theorem w_41 : walk 10547314 37074 5550606590439 5547293737069 1000 = some (5563353626046,
  5561162065934) := by decide +kernel

theorem u_41 : chkStep 10547314 (10 ^ 6) 1 38075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
