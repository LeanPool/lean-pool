/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.UnconditionalSchauderBasis
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_unconditionalSchauderBasis_of_finiteSignBound.{u_1, u_2} :
    ∀ {𝕜 : Type u_1} {E : Type u_2} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
      [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E] (x : ℕ → E),
      UnconditionalCriterion.HasDenseSpan.{u_1, u_2, 0} (𝕜 := 𝕜) x →
        (∀ (i : ℕ), x i ≠ 0) →
          ∀ (C : ℝ),
            0 ≤ C →
              UnconditionalCriterion.HasFiniteSignBound.{u_1, u_2, 0} (𝕜 := 𝕜) x C →
                ∃ (b : UnconditionalSchauderBasis' 𝕜 E), b.basis = x :=
  _root_.UnconditionalCriterion.exists_unconditionalSchauderBasis_of_finiteSignBound
