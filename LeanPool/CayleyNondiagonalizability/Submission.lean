/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CayleyNondiagonalizability.Main
meta import LeanPoolLinters.Challenge

/-! # Non-diagonalizability of the Cayley adjacency matrix -/

challenge_pair

open Razafimahatratra2612

/-- Non-diagonalizability of the Cayley adjacency matrix. -/
public theorem cayleyNotDiagonalizable :
    ∀ (F : Type) [Field F] [Fintype F],
      Fintype.card F % 4 = 3 → ¬ IsGammaDiagonalizable F :=
  Razafimahatratra2612.not_isGammaDiagonalizable_of_mod4
