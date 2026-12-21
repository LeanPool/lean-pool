/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

/-! # Prefix rows -/

@[expose] public section

namespace PathLaws.DL

/-- Read the initial `a + 1` row profiles. -/
def prefixRows {a b : ℕ} (f : RowProfiles (a + b)) : RowProfiles a :=
  fun j => f ⟨j.val, by omega⟩

end PathLaws.DL

end
