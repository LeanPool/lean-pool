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

theorem w_60 : walk 10952122 56074 5757553236946 5754098843115 1000 = some (5765685961012,
  5763642386784) := by decide +kernel

theorem u_60 : chkStep 10952122 (10 ^ 6) 1 57075 = true := by decide +kernel

theorem w_61 : walk 10969492 57074 5765685961012 5763642386784 1000 = some (5774232127020,
  5772465457376) := by decide +kernel

theorem u_61 : chkStep 10969492 (10 ^ 6) 1 58075 = true := by decide +kernel

theorem w_62 : walk 10986564 58074 5774232127020 5772465457376 1000 = some (5782428140501,
  5781342133566) := by decide +kernel

theorem u_62 : chkStep 10986564 (10 ^ 6) 1 59075 = true := by decide +kernel

theorem w_63 : walk 11003350 59074 5782428140501 5781342133566 1000 = some (5790869351332,
  5789687021711) := by decide +kernel

theorem u_63 : chkStep 11003350 (10 ^ 6) 1 60075 = true := by decide +kernel

theorem w_64 : walk 11019859 60074 5790869351332 5789687021711 1000 = some (5799075356816,
  5797989987529) := by decide +kernel

theorem u_64 : chkStep 11019859 (10 ^ 6) 1 61075 = true := by decide +kernel

theorem w_65 : walk 11036100 61074 5799075356816 5797989987529 1000 = some (5807050197565,
  5806255992421) := by decide +kernel

theorem u_65 : chkStep 11036100 (10 ^ 6) 1 62075 = true := by decide +kernel

end TernaryGoldbach.Prelim.SmallLiou
