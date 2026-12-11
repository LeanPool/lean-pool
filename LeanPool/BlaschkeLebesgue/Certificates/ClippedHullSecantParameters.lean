/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSecantComputation

/-! # Kernel-checked exact parameters of all 512 secant buckets -/

@[expose] public section


namespace BlaschkeLebesgue.Certificates.ClippedHull

open FixedPoint

theorem secant_parameter_checks : ∀ i : Fin 512,
    (1 / 4 : ℚ) < radiusSquaredCut i 512 ∧
    radiusSquaredCut i 512 < radiusSquaredCut (i + 1) 512 ∧
    radiusSquaredCut (i + 1) 512 ≤ 3 / 8 ∧
    0 < secantBudget i 512 ∧ secantBudget i 512 < 2 / 25 := by
  decide +kernel

theorem secant_sqrt_checks : ∀ i : Fin 513,
    (rationalInterval 128 (radiusSquaredCut i 512) (radiusSquaredCut i 512)).sqrtCheck = true := by
  decide +kernel

end BlaschkeLebesgue.Certificates.ClippedHull
