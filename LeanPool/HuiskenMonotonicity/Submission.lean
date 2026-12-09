/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.HuiskenMonotonicity.HeatKernel
public import LeanPool.HuiskenMonotonicity.MetricEvolution
public import LeanPool.HuiskenMonotonicity.TangentialCalculus
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_backwardHeatEquation_dimension_defect.{u_1} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {n : ℕ} {t₀ t : ℝ},
      t < t₀ →
        ∀ (x : E),
          deriv (fun (t' : ℝ) ↦ HuiskenMonotonicity.backwardHeatKernel n t₀ t' x) t +
              Laplacian.laplacian (E := E → ℝ)
                (HuiskenMonotonicity.backwardHeatKernel n t₀ t) x =
            HuiskenMonotonicity.backwardHeatKernel n t₀ t x *
              (HSub.hSub (α := ℝ) (↑n : ℝ) (↑(Module.finrank ℝ E) : ℝ) / (2 * (t₀ - t))) :=
  _root_.HuiskenMonotonicity.backwardHeatEquation_dimension_defect

public theorem problem_tangentialDivergence_of_isNormalAlong.{u_1, u_2, u_3} :
    ∀ {E₁ : Type u_1} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Idx : Type u_3} [Fintype Idx] {F ξ : E₁ → E} {x : E₁},
      ContDiffAt ℝ 2 F x →
        DifferentiableAt ℝ ξ x →
          HuiskenMonotonicity.IsNormalAlongNear F ξ x →
            ∀ (b : Idx → E₁) (gInv : Idx → Idx → ℝ),
              HuiskenMonotonicity.tangentialDivergence F ξ b gInv x =
                -Inner.inner ℝ (ξ x)
                    (HuiskenMonotonicity.meanCurvatureVectorFrame F b gInv x) :=
  _root_.HuiskenMonotonicity.tangentialDivergence_of_isNormalAlong

public theorem problem_tangentialDivergence_tangentialPart_position.{u_1, u_2, u_3} :
    ∀ {E₁ : Type u_1} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Idx : Type u_3} [Fintype Idx] [DecidableEq Idx] {F : E₁ → E}
      {x : E₁},
      ContDiffAt ℝ 2 F x →
        ∀ (b : Idx → E₁),
          Eq (α := Submodule ℝ E₁) (Submodule.span ℝ (Set.range b)) ⊤ →
            ∀ (gInv : E₁ → Idx → Idx → ℝ),
              (∀ᶠ (y : E₁) in nhds x, HuiskenMonotonicity.IsFrameInverse F b y (gInv y)) →
                (∀ (y : E₁) (i j : Idx), gInv y i j = gInv y j i) →
                  (∀ (k l : Idx),
                      DifferentiableAt ℝ (F := ℝ) (fun (y : E₁) ↦ gInv y k l) x) →
                    HuiskenMonotonicity.tangentialDivergence F
                        (fun (y : E₁) ↦
                          HuiskenMonotonicity.tangentialPart F b (gInv y) y (F y))
                        b (gInv x) x =
                      (↑(Fintype.card Idx) : ℝ) +
                        Inner.inner ℝ (F x)
                          (HuiskenMonotonicity.meanCurvatureNormal F b (gInv x) x) :=
  _root_.HuiskenMonotonicity.tangentialDivergence_tangentialPart_position

public theorem problem_hasDerivAt_contracted_frameGram.{u_1, u_2, u_3} :
    ∀ {E₁ : Type u_1} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Idx : Type u_3} [Fintype Idx] {Φ : ℝ × E₁ → E} {t : ℝ} {x : E₁},
      ContDiffAt ℝ 2 Φ (t, x) →
        ∀ (b : Idx → E₁) (weight : Idx → Idx → ℝ),
          (∀ (i j : Idx), weight i j = weight j i) →
            HasDerivAt
              (fun (s : ℝ) ↦
                ∑ i : Idx,
                  ∑ j : Idx,
                    weight i j *
                      HuiskenMonotonicity.frameGram (HuiskenMonotonicity.spatialSlice Φ s) b
                        x i j)
              (2 *
                HuiskenMonotonicity.tangentialDivergence
                  (HuiskenMonotonicity.spatialSlice Φ t)
                  (HuiskenMonotonicity.timeVelocity Φ t) b weight x)
              t :=
  _root_.HuiskenMonotonicity.hasDerivAt_contracted_frameGram
