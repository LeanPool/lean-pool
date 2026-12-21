/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex

/-! # Jump simplex -/

@[expose] public section

namespace PathLaws.DL

/-- The simplex of weakly ordered jump times within the given interval. -/
abbrev jumpSimplex (k : ℕ) (xy : TimeInterval) : Set (Fin k → ℝ) :=
  PathLaws.Polymer.SemiDiscrete.simplex k xy.val.1 xy.val.2

end PathLaws.DL

end
