/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Odlyzko.ExplicitFormula.PoitouEstimate
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_odlyzkoBound.{u_1} :
    ∀ (K : Type u_1) [Field K] [NumberField K]
      [NumberField.IsTotallyComplex K],
      18 ≤ Module.finrank ℚ K → |(↑(NumberField.discr K) : ℝ)| ≥ 8.25 ^ Module.finrank ℚ K :=
  _root_.NumberField.Odlyzko.odlyzkoBound
