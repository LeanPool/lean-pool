/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Ordered simplex -/

@[expose] public section


namespace PathLaws.Queues

/-- The open simplex of strictly descending times lying below the endpoint `y`. -/
def orderedSimplex (n : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i < y) ∧ StrictAnti x}

end PathLaws.Queues

end
