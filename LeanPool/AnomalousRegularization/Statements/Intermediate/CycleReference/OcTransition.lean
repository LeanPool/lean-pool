/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.StreamFlow
public import LeanPool.AnomalousRegularization.Statements.Construction.OcTauPP

/-! The renewal transition maps. -/

@[expose] public section

open Homogenization AVenhance

namespace AVRegularity

/-- `X_{m-1}(l₁ h, y, l₂ h)`, `h = τ_m''`, `φ = Φ (m-1)`. With `l₂ = l₁ + 1` this is the transition
`Υ_{l₁} = X_{m-1}(l₁ h, ·, (l₁+1) h)`; with `l₁ = l₂ + 1` it is the inverse `Υ_{l₂}⁻¹`. -/
noncomputable def ocTransition (α q : ℝ) (Λ m : ℕ) (φ : ℝ → Vec 2 → ℝ)
    (hφ : IsAdmissibleStream φ) (l₁ l₂ : ℤ) (y : Vec 2) : Vec 2 :=
  streamFlow φ hφ ((l₁ : ℝ) * ocTauPP α q Λ m) y ((l₂ : ℝ) * ocTauPP α q Λ m)

end AVRegularity
