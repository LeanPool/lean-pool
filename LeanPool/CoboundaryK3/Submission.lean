/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CoboundaryK3.Constant
public import LeanPool.CoboundaryK3.Replication
public import LeanPool.CoboundaryK3.Staircase
public import LeanPool.CoboundaryK3.Witnesses
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_h1_eq_all :
    ∀ (k : ℕ), 3 ≤ k → CoboundaryK3.h1 k = (↑k : ℝ) / 3 :=
  _root_.CoboundaryK3.h1_eq_all

public theorem problem_k_div_three_le_h1 :
    ∀ {k : ℕ},
      (∃ (α : Fin k → Fin k → CoboundaryK3.S3), 0 < CoboundaryK3.gaugeDist α) →
        (↑k : ℝ) / 3 ≤ CoboundaryK3.h1 k :=
  _root_.CoboundaryK3.k_div_three_le_h1

public theorem problem_stair_gaugeDist :
    ∀ (t : ℕ),
      CoboundaryK3.gaugeDist (k := 2 * t + 1) (CoboundaryK3.stair (2 * t + 1)) = t * (t + 1) :=
  _root_.CoboundaryK3.stair_gaugeDist

public theorem problem_h1_eq_four_mul :
    ∀ (q : ℕ), 0 < q → CoboundaryK3.h1 (4 * q) = (↑(4 * q) : ℝ) / 3 :=
  _root_.CoboundaryK3.h1_eq_four_mul

public theorem problem_witness_k8 :
    CoboundaryK3.defect CoboundaryK3.w8 = 72 ∧
      (∀ (β : Fin 8 → CoboundaryK3.S3), 27 ≤ CoboundaryK3.cost CoboundaryK3.w8 β) ∧
        (CoboundaryK3.cost CoboundaryK3.w8 fun (_x : Fin 8) ↦ 1) = 27 ∧ 72 * 3 = 8 * 27 :=
  _root_.CoboundaryK3.witness_k8
