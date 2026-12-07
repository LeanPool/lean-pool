/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SNumbers.SNumbers.MaxDifference
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_approximationNumber_le_e_mul_hilbertNumber.{u} :
    ∀ {𝕜 : Type u} [RCLike 𝕜] {X Y : Type u} [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
      (S : X →L[𝕜] Y) (n : ℕ),
      SNumbers.approximationNumber S n ≤
        Real.exp 1 * ((↑n : ℝ) + 1) * SNumbers.hilbertNumber S n :=
  _root_.SNumbers.approximationNumber_le_e_mul_hilbertNumber
