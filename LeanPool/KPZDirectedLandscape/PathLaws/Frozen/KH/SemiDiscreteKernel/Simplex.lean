/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Simplex -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The closed simplex of nondecreasing jump times between `x` and `y`. -/
def simplex (d : ℕ) (x y : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ => x) (fun _ => y) ∩ {w | Monotone w}

end PathLaws.Polymer.SemiDiscrete

end
