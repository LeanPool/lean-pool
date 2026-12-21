/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.Headline.DirectedLandscapeExistsUnique

/-! # Directed landscape exists unique -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL.Draft

theorem directedLandscape_exists_unique :
    ∃! P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), IsDirectedLandscapeLaw P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.directedLandscape_exists_unique_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL.Draft

end
-- FROZEN_ANCHOR_SUFFIX_END
