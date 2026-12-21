/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

/-! # Directed landscape domain -/

@[expose] public section

namespace PathLaws.DL.Draft

/-- The ordered space-time pairs on which the directed landscape is defined. -/
abbrev DirectedLandscapeDomain := {u : Fin 4 → ℝ // u 2 < u 3}

end PathLaws.DL.Draft

end
