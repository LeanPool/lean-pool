/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Construction.OcTau

/-! The index `l` of the renewal chart whose block `I_{m,l} = [(l-½)τ_m'', (l+½)τ_m'']` contains the
slot `kτ_m` of the odd pulse `k`. -/

@[expose] public noncomputable section

namespace AVRegularity

/-- `l = ⌊kτ_m/τ_m'' + ½⌋`: `(l-½)τ_m'' ≤ kτ_m < (l+½)τ_m''`. -/
def ocPulseChartIndex (α q : ℝ) (Λ m : ℕ) (k : ℤ) : ℤ :=
  ⌊(k : ℝ) * ocTau α q Λ m / ocTauPP α q Λ m + 1 / 2⌋

end AVRegularity
