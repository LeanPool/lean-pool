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

theorem w1036 : walk 14544900464999 2071814 629582 629947 4942691760889532 4942863517783713 2000 =
  some (630216, 630526, 4942997627097675, 4943142845861733) := by
  decide +kernel

theorem c1036 : Small.chkStep 14544900464999 1000000000000 1 (2071814 + 2000 + 1) = true := by
  decide +kernel

theorem w1037 : walk 14545864406437 2073814 630216 630526 4942997627097675 4943142845861733 2000 =
  some (630837, 631122, 4943296930286251, 4943430100286333) := by
  decide +kernel

theorem c1037 : Small.chkStep 14545864406437 1000000000000 1 (2073814 + 2000 + 1) = true := by
  decide +kernel

theorem w1038 : walk 14546827419587 2075814 630837 631122 4943296930286251 4943430100286333 2000 =
  some (631453, 631724, 4943593538914250, 4943719966611183) := by
  decide +kernel

theorem c1038 : Small.chkStep 14546827419587 1000000000000 1 (2075814 + 2000 + 1) = true := by
  decide +kernel

theorem w1039 : walk 14547789506235 2077814 631453 631724 4943593538914250 4943719966611183 2000 =
  some (632025, 632365, 4943868698367338, 4944028312542524) := by
  decide +kernel

theorem c1039 : Small.chkStep 14547789506235 1000000000000 1 (2077814 + 2000 + 1) = true := by
  decide +kernel

theorem w1040 : walk 14548750668161 2079814 632025 632365 4943868698367338 4944028312542524 2000 =
  some (632636, 632966, 4944162331437922, 4944317144234758) := by
  decide +kernel

theorem c1040 : Small.chkStep 14548750668161 1000000000000 1 (2079814 + 2000 + 1) = true := by
  decide +kernel

theorem w1041 : walk 14549710907142 2081814 632636 632966 4944162331437922 4944317144234758 2000 =
  some (633239, 633577, 4944451843203181, 4944610497904684) := by
  decide +kernel

theorem c1041 : Small.chkStep 14549710907142 1000000000000 1 (2081814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
