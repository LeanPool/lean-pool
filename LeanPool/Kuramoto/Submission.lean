/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Kuramoto.OrderParameter
public import LeanPool.Kuramoto.Weighted
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kuramotoR_norm_le_one :
    ∀ (N : ℕ), 0 < N → ∀ (θ : Fin N → ℝ), ‖kuramotoR N θ‖ ≤ 1 :=
  _root_.kuramotoR_norm_le_one

public theorem problem_weighted_lyapunov_descent :
    ∀ (K : ℝ),
      0 < K →
        ∀ (N : ℕ) (W : Fin N → Fin N → ℝ),
          (∀ (i j : Fin N), W i j = W j i) →
            ∀ (θ : Fin N → ℝ),
              ∑ i : Fin N,
                  weightedKuramotoF K N W i θ *
                    deriv
                      (fun (x : ℝ) ↦
                        weightedKuramotoV K N W
                          (Function.update (β := fun (_a : Fin N) ↦ ℝ) θ i x))
                      (θ i) ≤
                0 :=
  _root_.weighted_lyapunov_descent
