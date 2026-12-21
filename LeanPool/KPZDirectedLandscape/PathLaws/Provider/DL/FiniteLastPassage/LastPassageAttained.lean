/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Last passage attained -/

@[expose] public section

namespace PathLaws.DL

/-- The last-passage supremum is attained and dominates every length (DOV §2.1, E:lp-gaps-cont). -/
theorem lastPassage_attained_provider {k : ℕ} (f : RowProfiles k) (xy : TimeInterval) :
    ∃ t : jumpSimplex k xy, pathLength f xy t = lastPassage f xy ∧
      ∀ u : jumpSimplex k xy, pathLength f xy u ≤ pathLength f xy t :=
by
  exact lastPassage_attained_ordinary f xy

end PathLaws.DL

end
