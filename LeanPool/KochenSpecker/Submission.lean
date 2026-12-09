/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KochenSpecker.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_kochen_specker.{u_1} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {d : ℕ},
      3 ≤ d →
        ¬∃ (v : EuclideanSpace 𝕜 (Fin d) → Bool),
            ∀ (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))),
              ∃! i : Fin d, v ((b : Fin d → EuclideanSpace 𝕜 (Fin d)) i) = Bool.true :=
  _root_.KochenSpecker.kochen_specker

public theorem problem_not_isValuation.{u_1, u_2} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {E : Type u_2} [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] {d : ℕ},
      3 ≤ d → Module.finrank 𝕜 E = d → ∀ (v : E → Bool), ¬KochenSpecker.IsValuation 𝕜 d v :=
  _root_.KochenSpecker.not_isValuation

public theorem problem_kochen_specker_of_four_le.{u_1} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {d : ℕ},
      4 ≤ d →
        ¬∃ (v : EuclideanSpace 𝕜 (Fin d) → Bool),
            ∀ (b : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))),
              ∃! i : Fin d, v ((b : Fin d → EuclideanSpace 𝕜 (Fin d)) i) = Bool.true :=
  _root_.KochenSpecker.kochen_specker_of_four_le
