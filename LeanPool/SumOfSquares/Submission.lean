/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SumOfSquares.Soundness
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Artin
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Putinar
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_neg_le_apply.{u_1} :
    ∀ {σ : Type u_1} {A : SoS.System σ} {ℓ k q : ℕ} {Z η : ℝ}
      {E : SoS.PseudoExpectation σ ℓ} {g : MvPolynomial σ ℝ},
      0 ≤ η →
        E.ApproxSatisfies A η →
          k ≤ ℓ → SoS.Derives A k q Z g → -(η * Z) ≤ (E : MvPolynomial σ ℝ → ℝ) g :=
  _root_.SoS.Derives.neg_le_apply

public theorem problem_exists_ne_zero_isSumSq_mul_self_mul.{u_1} :
    ∀ {σ : Type u_1} [Finite σ] {f : MvPolynomial σ ℝ},
      (∀ (x : σ → ℝ), 0 ≤ (MvPolynomial.eval x : MvPolynomial σ ℝ → ℝ) f) →
        ∃ (h : MvPolynomial σ ℝ), h ≠ 0 ∧ IsSumSq (h * h * f) :=
  _root_.SoS.exists_ne_zero_isSumSq_mul_self_mul

public theorem problem_putinar.{u_1} :
    ∀ {σ : Type u_1} [Fintype σ] {A : SoS.System σ} {k₀ : ℕ} {Z₀ N₀ : ℝ},
      SoS.Derives A k₀ 1 Z₀
          (HSub.hSub (α := MvPolynomial σ ℝ) (β := MvPolynomial σ ℝ)
            ((MvPolynomial.C : ℝ → MvPolynomial σ ℝ) N₀ : MvPolynomial σ ℝ)
            (∑ i : σ, HPow.hPow (α := MvPolynomial σ ℝ) (MvPolynomial.X i) 2 :
              MvPolynomial σ ℝ)) →
        ∀ {g : MvPolynomial σ ℝ},
          (∀ (y : σ → ℝ),
              (∀ p ∈ A.ineq, 0 ≤ (MvPolynomial.eval y : MvPolynomial σ ℝ → ℝ) p) →
                (∀ e ∈ A.eq, (MvPolynomial.eval y : MvPolynomial σ ℝ → ℝ) e = 0) →
                  0 < (MvPolynomial.eval y : MvPolynomial σ ℝ → ℝ) g) →
            ∃ (k : ℕ) (Z : ℝ), SoS.Derives A k 1 Z g :=
  _root_.SoS.Derives.putinar
