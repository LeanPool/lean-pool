/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SeveralComplexVariables.SeveralComplexVariables.LocallyBounded
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_analyticOnNhd_of_separately_analytic_locally_bounded.{u_1, u_2} :
    ∀ {ι : Type u_1} {F : Type u_2} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (ι → ℂ)} {f : (ι → ℂ) → F},
      IsOpen U →
        (∀ z ∈ U,
            ∀ (i : ι),
              AnalyticAt.{0, 0, u_2} ℂ (F := F)
                (fun (w : ℂ) ↦ f (Function.update (β := fun (_a : ι) ↦ ℂ) z i w)) (z i)) →
          (∀ c ∈ U, ∃ (M : ℝ), ∀ᶠ (z : ι → ℂ) in nhds c, ‖f z‖ ≤ M) → AnalyticOnNhd ℂ f U :=
  _root_.SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded
