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

theorem w178 : walk 12787771372800 355814 108036 108284 4406926120202801 4407622665752755 2000 =
  some (108662, 108877, 4408680616469313, 4409284523988622) := by
  decide +kernel

theorem c178 : Small.chkStep 12787771372800 1000000000000 1 (355814 + 2000 + 1) = true := by
  decide +kernel

theorem w179 : walk 12793345290222 357814 108662 108877 4408680616469313 4409284523988622 2000 =
  some (109282, 109471, 4410408457849267, 4410940035735081) := by
  decide +kernel

theorem c179 : Small.chkStep 12793345290222 1000000000000 1 (357814 + 2000 + 1) = true := by
  decide +kernel

theorem w180 : walk 12798888311224 359814 109282 109471 4410408457849267 4410940035735081 2000 =
  some (109897, 110070, 4412113139719905, 4412599966188698) := by
  decide +kernel

theorem c180 : Small.chkStep 12798888311224 1000000000000 1 (359814 + 2000 + 1) = true := by
  decide +kernel

theorem w181 : walk 12804400776438 361814 109897 110070 4412113139719905 4412599966188698 2000 =
  some (110530, 110656, 4413857803500807, 4414215122364290) := by
  decide +kernel

theorem c181 : Small.chkStep 12804400776438 1000000000000 1 (361814 + 2000 + 1) = true := by
  decide +kernel

theorem w182 : walk 12809883020894 363814 110530 110656 4413857803500807 4414215122364290 2000 =
  some (111129, 111264, 4415499839257917, 4415881623941711) := by
  decide +kernel

theorem c182 : Small.chkStep 12809883020894 1000000000000 1 (363814 + 2000 + 1) = true := by
  decide +kernel

theorem w183 : walk 12815335374143 365814 111129 111264 4415499839257917 4415881623941711 2000 =
  some (111742, 111871, 4417171007810993, 4417536398080946) := by
  decide +kernel

theorem c183 : Small.chkStep 12815335374143 1000000000000 1 (365814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
