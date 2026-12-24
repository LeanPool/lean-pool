/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

/-! # Gap -/

@[expose] public section

namespace PathLaws.DL

/-- The difference of adjacent row heights at time `s`. -/
noncomputable def gap {k : ℕ} (f : RowProfiles k) (j : Fin k) (s : ℝ) : ℝ :=
  f j.succ s - f j.castSucc s

end PathLaws.DL

end
