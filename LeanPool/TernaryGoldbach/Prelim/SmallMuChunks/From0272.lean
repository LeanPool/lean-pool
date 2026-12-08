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

theorem w272 : walk 13210035370234 543814 165271 165332 4536148858110746 4536254998560868 2000 =
  some (165909, 165907, 4537319891514601, 4537310416073114) := by
  decide +kernel

theorem c272 : Small.chkStep 13210035370234 1000000000000 1 (543814 + 2000 + 1) = true := by
  decide +kernel

theorem w273 : walk 13213692918454 545814 165909 165907 4537319891514601 4537310416073114 2000 =
  some (166516, 166515, 4538429985284889, 4538422294176298) := by
  decide +kernel

theorem c273 : Small.chkStep 13213692918454 1000000000000 1 (545814 + 2000 + 1) = true := by
  decide +kernel

theorem w274 : walk 13217337137750 547814 166516 166515 4538429985284889 4538422294176298 2000 =
  some (167114, 167132, 4539519631178663, 4539546516411027) := by
  decide +kernel

theorem c274 : Small.chkStep 13217337137750 1000000000000 1 (547814 + 2000 + 1) = true := by
  decide +kernel

theorem w275 : walk 13220968124919 549814 167114 167132 4539519631178663 4539546516411027 2000 =
  some (167727, 167738, 4540632593127489, 4540646641015184) := by
  decide +kernel

theorem c275 : Small.chkStep 13220968124919 1000000000000 1 (549814 + 2000 + 1) = true := by
  decide +kernel

theorem w276 : walk 13224585975704 551814 167727 167738 4540632593127489 4540646641015184 2000 =
  some (168346, 168337, 4541752380736213, 4541730124743832) := by
  decide +kernel

theorem c276 : Small.chkStep 13224585975704 1000000000000 1 (551814 + 2000 + 1) = true := by
  decide +kernel

theorem w277 : walk 13228190784813 553814 168346 168337 4541752380736213 4541730124743832 2000 =
  some (168973, 168925, 4542882440594064, 4542789978654995) := by
  decide +kernel

theorem c277 : Small.chkStep 13228190784813 1000000000000 1 (553814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
