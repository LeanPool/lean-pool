/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ArnoldKAM.Arnold1963.Main.Theorem1
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_theorem1 :
    ∀ {n : ℕ} {H₀ : KamProject.Arnold1963.ComplexSpace n → ℂ}
      {G : Set (KamProject.Arnold1963.ComplexSpace n)}
      (_h : KamProject.Arnold1963.GlobalHamiltonianData n H₀ G) {ρ : NNReal} {κ : ℝ},
      0 < ρ →
        0 < κ →
          ∃ (M : ℝ),
            0 < M ∧
              ∀ (f : KamProject.Arnold1963.AnalyticPhaseFunction n G ρ),
                f.uniformNorm ≤ M → Nonempty (KamProject.Arnold1963.Theorem1Result n H₀ G ρ κ f) :=
  _root_.KamProject.Arnold1963.theorem1
