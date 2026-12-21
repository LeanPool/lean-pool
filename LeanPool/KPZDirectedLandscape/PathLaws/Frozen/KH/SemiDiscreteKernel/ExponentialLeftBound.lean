/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential left bound -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

def exponential_left_bound (f : ℝ → ℝ) : Prop :=
  ∃ C a R : ℝ, 0 < C ∧ 0 < a ∧ ∀ x ≤ R, |f x| ≤ C * Real.exp (a * x)

end PathLaws.Polymer.SemiDiscrete

end
