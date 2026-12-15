/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MatrixMultiplicationAllFields
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_omega_le_nine_quarters_all_fields.{u_1} :
    ∀ (F : Type u_1) [Field F],
      MatrixMultiplicationAllFields.MatrixMultiplication.Arithmetic.omega F ≤ 9 / 4 :=
  _root_.MatrixMultiplicationAllFields.omega_le_nine_quarters_all_fields
