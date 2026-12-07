/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NeumannCosine.Coefficients
public import LeanPool.NeumannCosine.Discrete.Laplacian
public import LeanPool.NeumannCosine.Discrete.ModalMinimumLimit
public import LeanPool.NeumannCosine.Sobolev.H2Neumann
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_hasSum_cosineCoeff :
    ∀ (L : ℝ),
      0 < L →
        ∀ {w w' : ℝ → ℝ},
          NeumannCosine.Coefficients.NeumannW21 L w w' →
            ∀ {x : ℝ},
              x ∈ Set.Icc 0 L →
                HasSum
                  (fun (k : ℕ) ↦
                    NeumannCosine.Coefficients.cosineCoeff L w k *
                      Real.cos ((↑k : ℝ) * Real.pi * x / L))
                  (w x) :=
  _root_.NeumannCosine.Coefficients.hasSum_cosineCoeff

public theorem problem_hasSum_cosineCoeff_2 :
    ∀ {L : ℝ},
      0 < L →
        ∀ {w w₁ w₂ : ℝ → ℝ},
          NeumannCosine.Sobolev.H2Neumann.H2 L w w₁ w₂ →
            NeumannCosine.Sobolev.H2Neumann.NeumannTrace L w₁ →
              ∃ (W : ℝ → ℝ),
                (∀ᵐ (x : ℝ), x ∈ Set.Ioo 0 L → w x = W x) ∧
                  ContinuousOn W (Set.Icc 0 L) ∧
                    ∀ x ∈ Set.Icc 0 L,
                      HasSum
                        (fun (k : ℕ) ↦
                          NeumannCosine.Coefficients.cosineCoeff L w k *
                            Real.cos ((↑k : ℝ) * Real.pi * x / L))
                        (W x) :=
  _root_.NeumannCosine.Sobolev.H2Neumann.H2.hasSum_cosineCoeff

public theorem problem_discreteCosineMode_exhaustion :
    ∀ (L : ℝ) (N : ℕ),
      L ≠ 0 →
        0 < N →
          ∀ (u : NeumannCosine.Discrete.Laplacian.GridFunction N),
            ∃ (c : NeumannCosine.Discrete.Laplacian.Grid N → ℝ),
              ∑ n : NeumannCosine.Discrete.Laplacian.Grid N,
                  c n • NeumannCosine.Discrete.Laplacian.discreteCosineMode N (↑n : ℕ) =
                u :=
  _root_.NeumannCosine.Discrete.Laplacian.discreteCosineMode_exhaustion

public theorem problem_discreteModalMin_tendsto :
    ∀ (f : ℝ → ℝ) (K L : ℝ),
      0 < K →
        0 < L →
          (∀ (x : ℝ), 0 < x → ContinuousAt f x) →
            (∀ (x : ℝ), 0 < x → K * x ≤ f x) →
              Filter.Tendsto (NeumannCosine.Discrete.ModalMinimumLimit.discreteModalMin f L)
                Filter.atTop
                (nhds (NeumannCosine.Discrete.ModalMinimumLimit.continuumModalInf f L)) :=
  _root_.NeumannCosine.Discrete.ModalMinimumLimit.discreteModalMin_tendsto
