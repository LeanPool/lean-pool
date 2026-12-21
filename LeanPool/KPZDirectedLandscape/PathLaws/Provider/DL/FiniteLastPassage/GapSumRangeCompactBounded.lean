/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-! # Gap sum range compact bounded -/

@[expose] public section

namespace PathLaws.DL

/-- The gap-sum range is nonempty, compact and bounded (DOV §2.1, E:lp-gaps-cont). -/
theorem gapSum_range_compact_bounded_provider {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (gapSum f (xy := xy))).Nonempty ∧
      IsCompact (Set.range (gapSum f (xy := xy))) ∧
      BddAbove (Set.range (gapSum f (xy := xy))) ∧
      BddBelow (Set.range (gapSum f (xy := xy))) :=
by
  exact gapSum_range_compact_bounded_ordinary f xy

end PathLaws.DL

end
