/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.MirekThiele.Estimates
public import LeanPool.MirekThiele.T1Theorem
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_localT1 :
    ∀ {d n : ℕ} (p : MirekThiele.HolderTuple n), MirekThiele.LocalT1 d n p :=
  sorry

public theorem problem_localTb_all :
    ∀ {d n : ℕ} (p : MirekThiele.HolderTuple n) (k : ℕ), MirekThiele.LocalTb d n k p :=
  sorry

public theorem problem_globalTb_all :
    ∀ {d n : ℕ} (p : MirekThiele.HolderTuple n), MirekThiele.GlobalTb d n p :=
  sorry

public theorem problem_carlesonEmbedding :
    ∀ {d : ℕ}, d ≠ 0 → ∀ (p : ℝ), MirekThiele.CarlesonEmbedding d p :=
  sorry
