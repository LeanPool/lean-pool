/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ExactMatrixExponents.LinearAlgebra.SpectralBooks.ExactExponent
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_square_exponent.{u_1} :
    ∀ (F : Type u_1) [Field F],
      MatrixMultiplicationAllFields.SpectralBooks.formalOmega F 1 1 1 = 9 / 4 :=
  _root_.MatrixMultiplicationAllFields.SpectralBooks.square_exponent

public theorem problem_dual_exponent.{u_1} :
    ∀ (F : Type u_1) [Field F],
      MatrixMultiplicationAllFields.SpectralBooks.formalAlpha F = 1 / 2 :=
  _root_.MatrixMultiplicationAllFields.SpectralBooks.dual_exponent

public theorem problem_rectangular_exponent.{u_1} :
    ∀ (F : Type u_1) [Field F] (a b c : ℝ),
      MatrixMultiplicationAllFields.SpectralBooks.formalOmega F a b c =
        have A := Max.max a 0;
        have B := Max.max b 0;
        have C := Max.max c 0;
        have x := Max.max A (Max.max B C);
        have z := Min.min A (Min.min B C);
        have y := A + B + C - x - z;
        x + y + Max.max ((x + y) * z - x * y) 0 ^ 2 / (4 * x * y * z) :=
  _root_.MatrixMultiplicationAllFields.SpectralBooks.rectangular_exponent
