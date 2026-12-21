/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Environment

/-! # Row profiles -/

@[expose] public section

namespace PathLaws.DL

/-- The continuous row profiles used in finite last-passage percolation. -/
abbrev RowProfiles (k : ℕ) := PathLaws.StationaryOCY.Environment k

end PathLaws.DL

end
