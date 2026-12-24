/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteIndexGap

/-! # Path length eq endpoints sub gap sum -/

@[expose] public section

namespace PathLaws.DL

/-- The exact finite-row specialization of DOV §2.1, equation E:lp-gaps. -/
theorem pathLength_eq_endpoints_sub_gapSum_provider {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (t : jumpSimplex k xy) :
    pathLength f xy t = f (Fin.last k) xy.val.2 - f 0 xy.val.1 - gapSum f t :=
  pathLength_eq_endpoints_sub_gapSum_aux f xy t

end PathLaws.DL

end
