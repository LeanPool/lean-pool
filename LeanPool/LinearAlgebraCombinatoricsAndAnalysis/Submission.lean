/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.ContDiffIsMeagreImage
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.DetPascalMatrix
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.MonoidRightZero
public import LeanPool.LinearAlgebraCombinatoricsAndAnalysis.SingularValuesSigmaTwo
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_sum_powersetCard_two_prod_singularValues_add_le.{u_1, u_2, u_3} :
    ∀ {𝕜 : Type u_1} [RCLike 𝕜] {E : Type u_2} [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F]
      [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]
      [FiniteDimensional 𝕜 F] (u v : E →ₗ[𝕜] F) (n : ℕ),
      ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
          ∏ i ∈ t, ((u + v).singularValues : ℕ → ℝ) i ≤
        ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
              ∏ i ∈ t, (u.singularValues : ℕ → ℝ) i +
            HMul.hMul (α := ℝ) (∑ j ∈ Finset.range n, (u.singularValues : ℕ → ℝ) j)
              (∑ j ∈ Finset.range n, (v.singularValues : ℕ → ℝ) j) +
          ∑ t ∈ Finset.powersetCard 2 (Finset.range n),
            ∏ i ∈ t, (v.singularValues : ℕ → ℝ) i :=
  _root_.LinearMap.sum_powersetCard_two_prod_singularValues_add_le

public theorem problem_det_pascal.{u_1} :
    ∀ (R : Type u_1) [CommRing R] (n : ℕ),
      Matrix.det (n := Fin n)
          ((Matrix.of : (Fin n → Fin n → R) → Matrix (Fin n) (Fin n) R) fun (i j : Fin n) ↦
            (↑(((↑i : ℕ) + (↑j : ℕ)).choose (↑i : ℕ)) : R)) =
        1 :=
  _root_.Matrix.det_pascal

public theorem problem_exists_forall_mul_eq_self_iff_of_finite.{u} :
    ∀ {M : Type u} [Monoid M] [Finite M],
      (∃ (p : M), ∀ (u : M), u * p = p) ↔
        (∀ (u v : M), ∃ (u' : M) (v' : M), u * u' = v * v') ∧
          ∀ (G : Type u) [Group G] (f : M →* G), f = 1 :=
  _root_.Monoid.exists_forall_mul_eq_self_iff_of_finite

public theorem problem_isMeagre_image.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {A : Set E} {f : E → E},
      ContDiffOn ℝ 1 f A → IsOpen A → ∀ {B : Set E}, B ⊆ A → IsMeagre B → IsMeagre (f '' B) :=
  _root_.ContDiffOn.isMeagre_image
