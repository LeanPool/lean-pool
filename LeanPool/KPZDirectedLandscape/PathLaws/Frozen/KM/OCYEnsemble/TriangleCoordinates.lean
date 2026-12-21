/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic

/-! # Triangle coordinates -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- The real entries of a triangular array below the prescribed top row. -/
abbrev TriangleCoordinates (N : ℕ) := (Σ k : Fin N, Fin (k.val + 1)) → ℝ

end PathLaws.Polymer.OCY

end
