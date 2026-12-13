/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Kuramoto.OrderParameter
public import LeanPool.Kuramoto.Weighted
public import LeanPool.Kuramoto.TwoNodeConvergence
public import LeanPool.Kuramoto.Detuned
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

public theorem problem_two_node_flow_tendsto_zero :
    ∀ (K h : ℝ), 0 < K → 0 < h → h * K ≤ 1 / 2 → ∀ θ₀ : Fin 2 → ℝ,
      Kuramoto.diameter θ₀ < Real.pi →
      Filter.Tendsto
        (fun k => Kuramoto.diameter (Kuramoto.discreteFlow K h 2 (fun _ _ => 1) θ₀ k))
        Filter.atTop (nhds 0) :=
  Kuramoto.two_node_flow_tendsto_zero

public theorem problem_memory_separation :
    ∀ {N : ℕ} [NeZero N] (K h γ R : ℝ),
      0 < K → h ≠ 0 → γ ≠ 0 → 0 < R →
      ∀ (W : Fin N → Fin N → ℝ) (w_min : ℝ), 0 < w_min →
      (∀ i j, i ≠ j → w_min ≤ W i j) →
      (∀ i j, 0 ≤ W i j) → (∀ i, Kuramoto.rowSum N W i ≤ R) →
      ∀ ω : Fin N → ℝ, 0 < Kuramoto.phaseMax ω - Kuramoto.phaseMin ω →
      (∀ θ Ω, Kuramoto.DetunedLocked K h W ω θ Ω →
        0 < (Kuramoto.phaseMax ω - Kuramoto.phaseMin ω) / (2 * K * R) ∧
        (Kuramoto.phaseMax ω - Kuramoto.phaseMin ω) / (2 * K * R) ≤ Kuramoto.diameter θ) ∧
      (∃ θ ν : Fin N → ℝ, Kuramoto.MemoryLocked K h γ W ω θ ν 0 ∧
        Kuramoto.diameter θ = 0) ∧
      (∀ θ ν Ω, Kuramoto.MemoryLocked K h γ W ω θ ν Ω →
        Kuramoto.diameter θ < Real.pi → Kuramoto.diameter θ = 0) :=
  Kuramoto.memory_separation
