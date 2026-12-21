/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

/-! # Adjacent row suffix -/

@[expose] public section

namespace PathLaws.DL

/-- Read the suffix of length `b + 1` after skipping `a + 1` rows. -/
def adjacentRowSuffix {a b : ℕ} (f : RowProfiles (a + b + 1)) : RowProfiles b :=
  fun j => f ⟨a + 1 + j.val, by omega⟩

end PathLaws.DL

end
