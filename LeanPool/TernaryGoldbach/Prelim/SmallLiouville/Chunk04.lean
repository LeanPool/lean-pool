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

theorem w_24 : walk 9955844 20074 5245559241814 5238862045318 1000 = some (5270401363267,
  5262633349257) := by decide +kernel

theorem u_24 : chkStep 9955844 (10 ^ 6) 1 21075 = true := by decide +kernel

theorem w_25 : walk 10002202 21074 5270401363267 5262633349257 1000 = some (5292098974046,
  5287295055345) := by decide +kernel

theorem u_25 : chkStep 10002202 (10 ^ 6) 1 22075 = true := by decide +kernel

theorem w_26 : walk 10046506 22074 5292098974046 5287295055345 1000 = some (5313905818360,
  5309793226037) := by decide +kernel

theorem u_26 : chkStep 10046506 (10 ^ 6) 1 23075 = true := by decide +kernel

theorem w_27 : walk 10088930 23074 5313905818360 5309793226037 1000 = some (5334311877840,
  5331812243416) := by decide +kernel

theorem u_27 : chkStep 10088930 (10 ^ 6) 1 24075 = true := by decide +kernel

theorem w_28 : walk 10129628 24074 5334311877840 5331812243416 1000 = some (5354810832011,
  5352011493181) := by decide +kernel

theorem u_28 : chkStep 10129628 (10 ^ 6) 1 25075 = true := by decide +kernel

theorem w_29 : walk 10168733 25074 5354810832011 5352011493181 1000 = some (5374281191558,
  5371647564906) := by decide +kernel

theorem u_29 : chkStep 10168733 (10 ^ 6) 1 26075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
