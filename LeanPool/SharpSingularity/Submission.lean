/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SharpSingularity
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter Topology SharpSingularity

public theorem problem_singular_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 IsSingular) (evenAtTop 3) (𝓝 (8 / 9)) :=
  SharpSingularity.singular_prob_cubic

public theorem problem_singular_twinFree_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => IsSingular G ∧ ¬ HasTwins G))
      (evenAtTop 3) (𝓝 0) :=
  SharpSingularity.singular_twinFree_prob_cubic

public theorem problem_tendsto_card_regularGraphs :
    ∀ (d : ℕ), 1 ≤ d →
      Tendsto (fun n : ℕ => ((regularGraphs n d).card * d.factorial ^ n : ℝ) /
        (n * d - 1).doubleFactorial) (evenAtTop d)
        (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) :=
  SharpSingularity.tendsto_card_regularGraphs
