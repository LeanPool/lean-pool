/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.GapSum
public import Mathlib.Topology.Order.Compact
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteLastPassage.GapSumRangeCompactBounded

/-! # Gap sum range compact bounded -/

@[expose] public section

namespace PathLaws.DL

theorem gapSum_range_compact_bounded {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    (Set.range (gapSum f (xy := xy))).Nonempty ∧
      IsCompact (Set.range (gapSum f (xy := xy))) ∧
      BddAbove (Set.range (gapSum f (xy := xy))) ∧
      BddBelow (Set.range (gapSum f (xy := xy))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.gapSum_range_compact_bounded_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
