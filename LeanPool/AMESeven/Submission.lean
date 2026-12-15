/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.AMESeven
meta import LeanPoolLinters.Challenge

/-! # Seven-party absolutely maximally entangled states -/

challenge_pair

open OpenQuantumProblem35

public theorem problem_ame_7_exists_iff : ∀ d : ℕ, 2 ≤ d → (ExistsAME 7 d ↔ 3 ≤ d) :=
  AME7.ame_7_exists_iff

public theorem problem_ame_7_2_not_exists : ¬ ExistsAME 7 2 :=
  AME72.ame_7_2_not_exists

public theorem problem_ame_7_2_not_exists_pauli : ¬ ExistsAME 7 2 :=
  AME72.PauliRoute.ame_7_2_not_exists
