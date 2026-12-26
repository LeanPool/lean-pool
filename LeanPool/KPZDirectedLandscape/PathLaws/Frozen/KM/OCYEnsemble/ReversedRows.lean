/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment

import Mathlib.Tactic.FunProp

/-! # Reversed rows -/

@[expose] public section

namespace PathLaws.Polymer.OCY

/-- Read the finite block of environmental rows in reverse order at nonnegative times. -/
def reversedRows (N : ℕ) (B : PathLaws.Polymer.SemiDiscrete.Environment) : InputPaths N :=
  fun i => ⟨fun t => B ((N : ℤ) - (i.val : ℤ)) t, by fun_prop⟩

end PathLaws.Polymer.OCY

end
