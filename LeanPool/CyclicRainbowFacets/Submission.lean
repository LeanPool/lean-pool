/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CyclicRainbowFacets.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_cyclicSperner :
    ∀ (d n : ℕ), 1 ≤ d → d + 2 ≤ n →
      ∀ (t : Fin n → ℝ), StrictMono t →
        ∀ (τ σ : Finset (Fin n)),
          KSS2301.IsCyclicFacet (d + 1) t τ →
          KSS2301.IsCyclicFacet (d + 1) t σ →
          σ ≠ τ →
          ∀ (v : Fin (d + 1) → Fin n),
            Function.Injective v →
            Finset.univ.image v = τ →
            ∃ col : Fin n → Fin (d + 1),
              (∀ k : Fin (d + 1), col (v k) = k) ∧
              KSS2301.IsRainbow col σ ∧
              ∀ ρ : Finset (Fin n),
                KSS2301.IsCyclicFacet (d + 1) t ρ → ρ ≠ τ → ρ ≠ σ →
                  ¬ KSS2301.IsRainbow col ρ :=
  _root_.KSS2301.cyclicSperner
