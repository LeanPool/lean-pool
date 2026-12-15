/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DavisKahan.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sinTheta_mem_and_bound.{u, v} :
    ∀ {𝕜 : Type u} [RCLike 𝕜] {E F G K : Type v} [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F]
      [InnerProductSpace 𝕜 F] [CompleteSpace F] [NormedAddCommGroup G]
      [InnerProductSpace 𝕜 G] [CompleteSpace G] [NormedAddCommGroup K]
      [InnerProductSpace 𝕜 K] [CompleteSpace K]
      (N : RotationOfEigenvectors.SymmetricNormingFunction) {A : E →ₗ.[𝕜] E} {A₀ : F →ₗ.[𝕜] F}
      {Λ₁ : G →ₗ.[𝕜] G} {E₀ : F →L[𝕜] E} {F₀ : K →L[𝕜] E} {F₁ : G →L[𝕜] E} {R : F →L[𝕜] E},
      IsSelfAdjoint A →
        IsSelfAdjoint A₀ →
          IsSelfAdjoint Λ₁ →
            RotationOfEigenvectors.IsTrialResidual A A₀ E₀ R →
              RotationOfEigenvectors.IsExactDecomposition A Λ₁ F₀ F₁ →
                ∀ {δ : ℝ},
                  0 < δ →
                    RotationOfEigenvectors.SylvesterGap A₀ Λ₁ δ →
                      N.Finite R →
                        N.Finite (RotationOfEigenvectors.directedSine E₀ F₀) ∧
                          δ * N.norm (RotationOfEigenvectors.directedSine E₀ F₀) ≤ N.norm R :=
  _root_.RotationOfEigenvectors.sinTheta_mem_and_bound
