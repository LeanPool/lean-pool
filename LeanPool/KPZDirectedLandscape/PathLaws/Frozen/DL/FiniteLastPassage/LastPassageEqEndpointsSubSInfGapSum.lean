/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.GapSum
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteLastPassage.LastPassageEqEndpointsSubSInfGapSum

/-! # Last passage eq endpoints sub S inf gap sum -/

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_eq_endpoints_sub_sInf_gapSum {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) :
    lastPassage f xy = f (Fin.last k) xy.val.2 - f 0 xy.val.1 -
      sInf (Set.range (gapSum f (xy := xy))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_eq_endpoints_sub_sInf_gapSum_provider f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
