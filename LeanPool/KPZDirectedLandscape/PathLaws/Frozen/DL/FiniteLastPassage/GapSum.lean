/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.Gap
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.JumpSimplex

/-! # Gap sum -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- The sum of the adjacent row differences at the jump times. -/
noncomputable def gapSum {k : ℕ} (f : RowProfiles k) {xy : TimeInterval}
    (t : jumpSimplex k xy) : ℝ :=
  ∑ j : Fin k, gap f j (t.val j)

end PathLaws.DL

end
