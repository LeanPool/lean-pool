/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SardMoreira.MainTheorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_dimH_image_le_sardMoreiraBound_of_finrank_le.{u_1, u_2} :
    ∀ {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {k p : ℕ}
      {α : (↑unitInterval : Type)},
      p < Module.finrank ℝ E →
        k ≠ 0 →
          ∀ {f : E → F} {s : Set E},
            (∀ x ∈ s, ContDiffMoreiraHolderAt k α f x) →
              (∀ x ∈ s,
                  Module.finrank.{0, u_2} ℝ
                      ↥(LinearMap.range (↑(fderiv ℝ f x) : E →ₗ[ℝ] F)) ≤
                    p) →
                dimH (f '' s) ≤ (↑(sardMoreiraBound (Module.finrank ℝ E) k α p) : ENNReal) :=
  _root_.dimH_image_le_sardMoreiraBound_of_finrank_le
