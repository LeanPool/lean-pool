/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Monlib4.RepTheory.AutMat
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_aut_mat_inner.{u_1, u_2} :
    ∀ {n : Type u_1} {𝕜 : Type u_2} [Field 𝕜] [Fintype n]
      [DecidableEq n] (f : Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜),
      ∃ (T : (n → 𝕜) ≃ₗ[𝕜] n → 𝕜),
        f =
          @Matrix.Algebra.autInner _ _ _ _ _
            ((LinearMap.toMatrix' : ((n → 𝕜) →ₗ[𝕜] n → 𝕜) → Matrix n n 𝕜)
              (↑T : (n → 𝕜) →ₗ[𝕜] n → 𝕜))
            T.toInvertibleMatrix :=
  _root_.Matrix.aut_mat_inner
