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

theorem w166 : walk 12718342227011 331814 100800 100922 4385871107992690 4386200405847856 2000 =
  some (101409, 101530, 4387701010622888, 4388027214142767) := by
  decide +kernel

theorem c166 : Small.chkStep 12718342227011 1000000000000 1 (331814 + 2000 + 1) = true := by
  decide +kernel

theorem w167 : walk 12724315692799 333814 101409 101530 4387701010622888 4388027214142767 2000 =
  some (102007, 102151, 4389487116482990, 4389881939980889) := by
  decide +kernel

theorem c167 : Small.chkStep 12724315692799 1000000000000 1 (333814 + 2000 + 1) = true := by
  decide +kernel

theorem w168 : walk 12730253688070 335814 102007 102151 4389487116482990 4389881939980889 2000 =
  some (102599, 102781, 4391244685343641, 4391752493189234) := by
  decide +kernel

theorem c168 : Small.chkStep 12730253688070 1000000000000 1 (335814 + 2000 + 1) = true := by
  decide +kernel

theorem w169 : walk 12736156631589 337814 102599 102781 4391244685343641 4391752493189234 2000 =
  some (103215, 103383, 4393062525922500, 4393529515834135) := by
  decide +kernel

theorem c169 : Small.chkStep 12736156631589 1000000000000 1 (337814 + 2000 + 1) = true := by
  decide +kernel

theorem w170 : walk 12742024934746 339814 103215 103383 4393062525922500 4393529515834135 2000 =
  some (103810, 104004, 4394808437739969, 4395351514769192) := by
  decide +kernel

theorem c170 : Small.chkStep 12742024934746 1000000000000 1 (339814 + 2000 + 1) = true := by
  decide +kernel

theorem w171 : walk 12747859001731 341814 103810 104004 4394808437739969 4395351514769192 2000 =
  some (104418, 104613, 4396581997329471, 4397127969921859) := by
  decide +kernel

theorem c171 : Small.chkStep 12747859001731 1000000000000 1 (341814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
