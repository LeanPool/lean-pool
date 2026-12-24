/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.DensityLifting.Main
meta import LeanPoolLinters.Challenge

/-! # DensityLifting exercises -/

challenge_pair

open DasGhoshAziz2501Q326

public theorem problem_exists_not_weaklyDLI_uncountable :
    ∃ S : ArithmeticSequence, ¬ WeaklyDLI S ∧
      ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S} :=
  DasGhoshAziz2501Q326.exists_not_weaklyDLI_uncountable

public theorem problem_not_mainStatement :
    ¬ MainStatement :=
  DasGhoshAziz2501Q326.not_mainStatement
