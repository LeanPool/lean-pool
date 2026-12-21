/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.PathLength

/-! # Last passage -/

@[expose] public section

namespace PathLaws.DL

/-- The supremum of path lengths over all admissible jump times. -/
noncomputable def lastPassage {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) : ℝ :=
  sSup (Set.range (pathLength f xy))

end PathLaws.DL

end
