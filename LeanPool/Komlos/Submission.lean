/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Komlos.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_discrepancy_le_of_forall_sum_sq_le_one.{u_1, u_2} :
    ∀ {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n]
      (A : Matrix m n ℝ), (∀ (j : n), ∑ i : m, A i j ^ 2 ≤ 1) → Komlos.discrepancy A ≤ 36 :=
  _root_.Komlos.discrepancy_le_of_forall_sum_sq_le_one
