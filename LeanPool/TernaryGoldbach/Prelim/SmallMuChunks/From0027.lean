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

theorem w27 : walk 10929797930405 53814 16370 16350 3833382465930534 3832916558594599 2000 = some
  (16978, 16956, 3844475105021173, 3843975044087929) := by
  decide +kernel

theorem c27 : Small.chkStep 10929797930405 1000000000000 1 (53814 + 2000 + 1) = true := by
  decide +kernel

theorem w28 : walk 10965003537709 55814 16978 16956 3844475105021173 3843975044087929 2000 = some
  (17545, 17604, 3854450858882006, 3855385872199690) := by
  decide +kernel

theorem c28 : Small.chkStep 10965003537709 1000000000000 1 (55814 + 2000 + 1) = true := by
  decide +kernel

theorem w29 : walk 10999011746013 57814 17545 17604 3854450858882006 3855385872199690 2000 = some
  (18128, 18233, 3864365058484207, 3866080404553777) := by
  decide +kernel

theorem c29 : Small.chkStep 10999011746013 1000000000000 1 (57814 + 2000 + 1) = true := by
  decide +kernel

theorem w30 : walk 11031901333085 59814 18128 18233 3864365058484207 3866080404553777 2000 = some
  (18759, 18824, 3874745048221529, 3875795865986982) := by
  decide +kernel

theorem c30 : Small.chkStep 11031901333085 1000000000000 1 (59814 + 2000 + 1) = true := by
  decide +kernel

theorem w31 : walk 11063743552061 61814 18759 18824 3874745048221529 3875795865986982 2000 = some
  (19362, 19437, 3884350244399905, 3885550299212033) := by
  decide +kernel

theorem c31 : Small.chkStep 11063743552061 1000000000000 1 (61814 + 2000 + 1) = true := by
  decide +kernel

theorem w32 : walk 11094603055504 63814 19362 19437 3884350244399905 3885550299212033 2000 = some
  (20005, 20006, 3894275672820636, 3894325335771813) := by
  decide +kernel

theorem c32 : Small.chkStep 11094603055504 1000000000000 1 (63814 + 2000 + 1) = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SmallMu
