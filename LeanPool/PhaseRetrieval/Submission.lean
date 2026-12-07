/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PhaseRetrieval.DimdPoly
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_stable_phase_retrieval :
    ∀ {d : ℕ},
      0 < d →
        ∀ (κ : Fin d → ℕ),
          ∀ P ∈ DimdPolyShowcaseChallenge.TrueHermitePolys κ,
            ∃ (M : ℝ),
              0 < M ∧
                ∀ Q ∈ DimdPolyShowcaseChallenge.TrueHermiteFunctions κ,
                  ∃ (θ : ℂ),
                    ‖θ‖ = 1 ∧
                      ∫ (z : Fin d → ℂ),
                          ‖P z -
                                θ *
                                  (↑(↑Q : (Fin d → ℂ) →ₘ[DimdPolyShowcaseChallenge.γ] ℂ) :
                                      (Fin d → ℂ) → ℂ)
                                    z‖ ^
                            2 ∂DimdPolyShowcaseChallenge.γ ≤
                        M ^ 2 *
                          ∫ (z : Fin d → ℂ),
                            (‖P z‖ -
                                ‖(↑(↑Q : (Fin d → ℂ) →ₘ[DimdPolyShowcaseChallenge.γ] ℂ) :
                                      (Fin d → ℂ) → ℂ)
                                    z‖) ^
                              2 ∂DimdPolyShowcaseChallenge.γ :=
  _root_.DimdPolyShowcaseChallenge.stable_phase_retrieval
