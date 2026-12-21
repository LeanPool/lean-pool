/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

-- FROZEN_ANCHOR_PREFIX_BEGIN
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.LeftOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.RightOfSeam
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.PrefixRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteComposition.CommonRowSuffix
import LeanPool.KPZDirectedLandscape.PathLaws.Provider.DL.FiniteComposition.LastPassageCompCommonRow

/-! # Last passage comp common row -/

@[expose] public section

namespace PathLaws.DL

theorem lastPassage_comp_common_row (a b : ℕ) (f : RowProfiles (a + b))
    (xy : TimeInterval) :
    lastPassage f xy =
      sSup (Set.range (fun z : Set.Icc xy.val.1 xy.val.2 =>
        lastPassage (prefixRows (a := a) (b := b) f) (TimeInterval.leftOfSeam xy z) +
          lastPassage (commonRowSuffix (a := a) (b := b) f)
            (TimeInterval.rightOfSeam xy z))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.DL.lastPassage_comp_common_row_provider a b f xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.DL

end
-- FROZEN_ANCHOR_SUFFIX_END
