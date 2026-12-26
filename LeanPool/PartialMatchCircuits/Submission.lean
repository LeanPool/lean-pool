/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PartialMatchCircuits.Main
meta import LeanPoolLinters.Challenge

/-! # Partial-match circuit bounds -/

challenge_pair

open Ye2612

/-- Partial-match circuit bounds. -/
public theorem partialMatchSignedDegreeBound :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ d : ℕ, 1 ≤ d →
        let N := kBlock * d
        ∃ C : PM1Circuit (partialMatchKron N),
          (C.maxDeg : ℝ) ≤
            ((N : ℝ) + 1) * max (((N : ℝ) + 1) ^ 2) (C₀ * (N : ℝ)) *
              (2 : ℝ) ^ (certR0 * (N : ℝ)) :=
  Ye2612.exists_pm1_circuits_below_r0

/-- Partial-match circuit bounds. -/
public theorem partialMatchExponentBound :
    gammaDeltaExactZ ≤ certR0 :=
  Ye2612.theorem1_exponent_le

/-- Partial-match circuit bounds. -/
public theorem partialMatchBeatsFredmanVolper :
    gammaDeltaExactZ < gammaFV :=
  Ye2612.theorem1_question1228
