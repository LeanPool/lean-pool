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

theorem w_42 : walk 10573239 38074 5563353626046 5561162065934 1000 = some (5576261895179,
  5574179109898) := by decide +kernel

theorem u_42 : chkStep 10573239 (10 ^ 6) 1 39075 = true := by decide +kernel

theorem w_43 : walk 10598509 39074 5576261895179 5574179109898 1000 = some (5589066966226,
  5586644179844) := by decide +kernel

theorem u_43 : chkStep 10598509 (10 ^ 6) 1 40075 = true := by decide +kernel

theorem w_44 : walk 10623156 40074 5589066966226 5586644179844 1000 = some (5601266905480,
  5599091509268) := by decide +kernel

theorem u_44 : chkStep 10623156 (10 ^ 6) 1 41075 = true := by decide +kernel

theorem w_45 : walk 10647210 41074 5601266905480 5599091509268 1000 = some (5612984691368,
  5611428088355) := by decide +kernel

theorem u_45 : chkStep 10647210 (10 ^ 6) 1 42075 = true := by decide +kernel

theorem w_46 : walk 10670699 42074 5612984691368 5611428088355 1000 = some (5624633972869,
  5623268124579) := by decide +kernel

theorem u_46 : chkStep 10670699 (10 ^ 6) 1 43075 = true := by decide +kernel

theorem w_47 : walk 10693649 43074 5624633972869 5623268124579 1000 = some (5636730230544,
  5634122075650) := by decide +kernel

theorem u_47 : chkStep 10693649 (10 ^ 6) 1 44075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
