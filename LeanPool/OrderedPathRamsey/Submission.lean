/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.OrderedPathRamsey.Assemble
meta import LeanPoolLinters.Challenge

/-! # Main theorem statement -/

challenge_pair

public theorem orderedPathRamseyUpperBound :
    ∀ (t : ℕ), 1 ≤ t → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      (GJJ2401.orderedRamseyNumber (GJJ2401.pathPower n t) (GJJ2401.pathPower n t) : ℝ) ≤
        C * (n : ℝ) ^ (2 + ε) :=
  GJJ2401.pathPowerQuadratic
