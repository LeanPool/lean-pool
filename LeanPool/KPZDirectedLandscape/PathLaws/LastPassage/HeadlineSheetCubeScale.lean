/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-! # Headline sheet cube scale -/

@[expose] public section

namespace PathLaws.DL

/-- The sum of two positive cube scales has a positive cube root, as used in
DOV `P:geod-eqn`. -/
theorem airySheet_positive_cube_sum (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 = s ^ 3 + t ^ 3 := by
  -- The sum of the cubes is positive, so its one-third real power is positive.
  let u : ℝ := s ^ 3 + t ^ 3
  have hu : 0 < u := by
    dsimp [u]
    positivity
  let r : ℝ := u ^ ((1 : ℝ) / 3)
  have hr : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos hu _
  refine ⟨r, hr, ?_⟩
  -- Combining the exponents shows that cubing this root recovers the sum.
  dsimp [r]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  simp [u]

end PathLaws.DL
