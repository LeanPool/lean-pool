/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RiemannRochFunctionFields.CoordinateFree.RiemannRoch
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_riemann_roch.{u_1, u_2} :
    ∀ (k : Type u_1) (K : Type u_2) [Field k] [Field K]
      [Algebra k K] [Algebra.{u_1, u_2} (Polynomial k) K]
      [Algebra.{u_1, u_2} (RatFunc k) K]
      [IsScalarTower k (Polynomial k) K]
      [IsScalarTower.{u_1, u_1, u_2} (Polynomial k) (RatFunc k) K]
      [FunctionField k K] [Algebra.IsSeparable.{u_1, u_2} (RatFunc k) K]
      [FunctionField.IsFullConstantField k K] {W : FunctionField.Divisor k K},
      FunctionField.IsCanonical k K W →
        ∀ (D : FunctionField.Divisor k K),
          (↑(FunctionField.ell k K D) : ℤ) =
            FunctionField.Divisor.deg k K D + 1 - (↑(FunctionField.genus k K) : ℤ) +
              (↑(FunctionField.ell k K (W - D)) : ℤ) :=
  _root_.FunctionField.riemann_roch
