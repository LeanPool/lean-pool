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

theorem w_30 : walk 10206367 26074 5374281191558 5371647564906 1000 = some (5393251819111,
  5390311437096) := by decide +kernel

theorem u_30 : chkStep 10206367 (10 ^ 6) 1 27075 = true := by decide +kernel

theorem w_31 : walk 10242636 27074 5393251819111 5390311437096 1000 = some (5411430367565,
  5408402253677) := by decide +kernel

theorem u_31 : chkStep 10242636 (10 ^ 6) 1 28075 = true := by decide +kernel

theorem w_32 : walk 10277635 28074 5411430367565 5408402253677 1000 = some (5429420434689,
  5425411996380) := by decide +kernel

theorem u_32 : chkStep 10277635 (10 ^ 6) 1 29075 = true := by decide +kernel

theorem w_33 : walk 10311451 29074 5429420434689 5425411996380 1000 = some (5446843094514,
  5441805471354) := by decide +kernel

theorem u_33 : chkStep 10311451 (10 ^ 6) 1 30075 = true := by decide +kernel

theorem w_34 : walk 10344160 30074 5446843094514 5441805471354 1000 = some (5463781241090,
  5457577234813) := by decide +kernel

theorem u_34 : chkStep 10344160 (10 ^ 6) 1 31075 = true := by decide +kernel

theorem w_35 : walk 10375833 31074 5463781241090 5457577234813 1000 = some (5479680107524,
  5473352142636) := by decide +kernel

theorem u_35 : chkStep 10375833 (10 ^ 6) 1 32075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
