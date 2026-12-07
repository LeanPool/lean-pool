/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LieTrotter.Basic
public import LeanPool.LieTrotter.Commutator
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_norm_trotter_sub_le_commutator.{u_1} :
    ∀ {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
      [NormOneClass 𝔸] (A B : 𝔸) (n : ℕ),
      1 ≤ n →
        ‖(NormedSpace.exp (HSMul.hSMul (α := ℝ) (↑n : ℝ)⁻¹ A) *
                  NormedSpace.exp (HSMul.hSMul (α := ℝ) (↑n : ℝ)⁻¹ B)) ^
                n -
              NormedSpace.exp (A + B)‖ ≤
          ‖A * B - B * A‖ / (2 * (↑n : ℝ)) * Real.exp (‖A‖ + ‖B‖) :=
  _root_.LieTrotter.norm_trotter_sub_le_commutator

public theorem problem_trotter_product.{u_1} :
    ∀ {𝔸 : Type u_1} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
      [NormOneClass 𝔸] (A B : 𝔸),
      Filter.Tendsto
        (fun (n : ℕ) ↦
          (NormedSpace.exp (HSMul.hSMul (α := ℝ) (↑n : ℝ)⁻¹ A) *
              NormedSpace.exp (HSMul.hSMul (α := ℝ) (↑n : ℝ)⁻¹ B)) ^
            n)
        Filter.atTop (nhds (NormedSpace.exp (A + B))) :=
  _root_.LieTrotter.trotter_product
