/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Int.Basic

/-! # Row level -/

@[expose] public section

namespace PathLaws.DL

/-- Translate the finite row index to the corresponding descending integer row level. -/
def rowLevel {k : ℕ} (ℓ : ℤ) (j : Fin (k + 1)) : ℤ :=
  ℓ - (j.val : ℤ)

end PathLaws.DL

end
