/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints

/-! # Time interval -/

@[expose] public section

namespace PathLaws.DL

/-- An ordered pair of real endpoints specifying a closed time interval. -/
abbrev TimeInterval := PathLaws.Polymer.SemiDiscrete.OrderedEndpoints

end PathLaws.DL

end
