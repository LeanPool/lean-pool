/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PartialRegularity.Extension
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_irregularPrimes_isBigO :
    ∀ (α : ℝ),
      1 / 2 < α →
        Asymptotics.IsBigO (E := ℝ) (F := ℝ) Filter.atTop
          (fun (X : ℕ) ↦
            (↑(LeanPool.PartialRegularity.Extension.irregularPrimesUpTo α X).ncard : ℝ))
          fun (X : ℕ) ↦ (↑X : ℝ) / Real.log (↑X : ℝ) ^ (2 * α) :=
  _root_.LeanPool.PartialRegularity.Extension.irregularPrimes_isBigO
