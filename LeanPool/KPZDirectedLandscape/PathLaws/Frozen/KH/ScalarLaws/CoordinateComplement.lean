/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Coordinate complement -/

@[expose] public section

open Set

namespace PathLaws

/-- Preserve the first component and remove coordinate `j` of the second component. -/
def coordinateComplement {E : Type*} {n : ℕ} (j : Fin n)
    (z : E × (Fin n → ℝ)) : E × ({i : Fin n // i ≠ j} → ℝ) :=
  (z.1, fun i => z.2 i)

end PathLaws

end
