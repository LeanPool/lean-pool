/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Erdos865.Main
public import LeanPool.Erdos865.Sharpness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_erdos865_upper_bound :
    ∀ (N : ℕ), ∀ A ⊆ Finset.Icc 1 N, Erdos865.IsTripleFree A → 8 * A.card ≤ 5 * N + 53 :=
  _root_.Erdos865.erdos865_upper_bound

public theorem problem_sharpness :
    ∀ {M : ℕ},
      1 ≤ M → ∃ A ⊆ Finset.Icc 1 (8 * M), Erdos865.IsTripleFree A ∧ 8 * A.card = 5 * (8 * M) + 16 :=
  _root_.Erdos865.sharpness
