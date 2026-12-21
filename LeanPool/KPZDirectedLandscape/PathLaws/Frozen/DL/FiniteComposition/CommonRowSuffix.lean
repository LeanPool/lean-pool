/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

/-! # Common row suffix -/

@[expose] public section

namespace PathLaws.DL

/-- Read the suffix beginning at the row shared with the prefix. -/
def commonRowSuffix {a b : ℕ} (f : RowProfiles (a + b)) : RowProfiles b :=
  fun j => f ⟨a + j.val, by omega⟩

end PathLaws.DL

end
