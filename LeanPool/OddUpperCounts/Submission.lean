/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OddUpperCounts.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statement -/

challenge_pair

public theorem oddUpperCountsLimit :
    Filter.Tendsto (fun n : ℕ =>
      Real.logb 2 ((OMA.OddUpperCounts.F n).card : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (Real.logb 2 (3 / 2))) :=
  OMA.solution
