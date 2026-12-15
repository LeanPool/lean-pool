/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CryptidsGoldbach.BrocardSemantics
public import LeanPool.CryptidsGoldbach.Semantics
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_halts_candidate_iff_not_goldbach :
    ConjectureMachines.Goldbach21.candidate.Halts ↔ ¬ConjectureMachines.GoldbachConjecture :=
  _root_.ConjectureMachines.Goldbach21.Semantics.halts_candidate_iff_not_goldbach

public theorem problem_halts_brocard28_iff_exists_square :
    ConjectureMachines.Halts ConjectureMachines.Brocard28.brocard28 ↔
      ∃ (n : ℕ), 7 < n ∧ IsSquare (n.factorial + 1) :=
  _root_.ConjectureMachines.Brocard28.halts_brocard28_iff_exists_square
