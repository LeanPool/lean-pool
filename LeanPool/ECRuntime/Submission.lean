/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ECRuntime.RLSAllDimensionPaperSharpCentered
public import LeanPool.ECRuntime.RandomStakeCouponSharpPaperCentered
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_proposed_randomStakeCoupon_allDimensionPaperSharpCentered :
    Filter.Tendsto
      (fun (n : ℕ) ↦
        if hn : 0 < n then
          (∑ x : ECRuntime.BitString n,
                (ECRuntime.runtimeSup (ECRuntime.randomStakeCouponTransition hn)
                    {ECRuntime.allOnes n} x).toReal) /
              2 ^ n -
            (↑n : ℝ) *
              ((ECRuntime.harmonicReal (n / 2) + ECRuntime.harmonicReal ((n + 1) / 2)) / 2)
        else 0)
      Filter.atTop (nhds (-(1 / 2))) :=
  _root_.ECRuntime.proposed_randomStakeCoupon_allDimensionPaperSharpCentered

public theorem problem_proposed_strictMonotoneRLS_allDimensionPaperSharpCentered :
    ∀ (fitness : (n : ℕ) → ECRuntime.BitString n → ℝ),
      (∀ (n : ℕ), ECRuntime.CandidateCoordinateStrictMonotonicity (fitness n)) →
        Filter.Tendsto
          (fun (n : ℕ) ↦
            if hn : 0 < n then
              ECRuntime.strictMonotoneRLSUniformInitialMean hn (fitness n) -
                (↑n : ℝ) *
                  ((ECRuntime.harmonicReal (n / 2) + ECRuntime.harmonicReal ((n + 1) / 2)) / 2)
            else 0)
          Filter.atTop (nhds (-(1 / 2))) :=
  _root_.ECRuntime.proposed_strictMonotoneRLS_allDimensionPaperSharpCentered
