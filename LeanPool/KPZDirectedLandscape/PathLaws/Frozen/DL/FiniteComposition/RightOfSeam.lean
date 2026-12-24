/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.TimeInterval

/-! # Right of seam -/

@[expose] public section

namespace PathLaws.DL

/-- The portion of the time interval to the right of the seam, including the seam. -/
def TimeInterval.rightOfSeam (xy : TimeInterval) (z : Set.Icc xy.val.1 xy.val.2) :
    TimeInterval :=
  ⟨(z.val, xy.val.2), z.property.2⟩

end PathLaws.DL

end
