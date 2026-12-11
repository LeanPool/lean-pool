/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
module

public import LeanPool.AnomalousRegularization.Proofs.Construction.ExistsFastProfile

/-! Existence of a fast time profile: a cutoff function `ζ` as in display (1.2) of the paper. -/

@[expose] public section

namespace AVRegularity

/-- An admissible fast profile `ζ` (display (1.2) of the paper) exists. -/
theorem exists_isFastProfile : ∃ ζ : ℝ → ℝ, IsFastProfile ζ :=
  by exact AVRegularity.Providers.exists_isFastProfile

end AVRegularity
