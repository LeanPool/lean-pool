/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Redhill.BB94
public import LeanPool.Redhill.General.Main
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_not_ramaekersConjecture_ge_six :
    ∀ {n : ℕ}, 6 ≤ n → ¬RamaekersConjecture n :=
  _root_.not_ramaekersConjecture_ge_six

public theorem problem_le_quality_nConjectureTuples :
    ∀ {n : ℕ}, 3 ≤ n → (↑(2 * n - 5) : ENNReal) ≤ quality (nConjectureTuples n) :=
  _root_.le_quality_nConjectureTuples
