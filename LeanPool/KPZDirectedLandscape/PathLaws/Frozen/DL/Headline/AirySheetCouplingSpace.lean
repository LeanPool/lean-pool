/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.RowProfiles

/-! # Airy sheet coupling space -/

@[expose] public section

namespace PathLaws.DL.Draft

abbrev AirySheetCouplingSpace := C(ℝ × ℝ, ℝ) × (∀ n : ℕ, RowProfiles n)

end PathLaws.DL.Draft

end
