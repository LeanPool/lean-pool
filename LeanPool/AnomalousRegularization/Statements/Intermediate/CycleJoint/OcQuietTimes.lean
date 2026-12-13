/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcPulseStream
public import LeanPool.AnomalousDiffusion.AVenhance.Statements.Construction.StreamVel

/-! The quiet times of the level-`m` pulses, the physical times at which the pulse velocity vanishes
(in cell time this is the characterisation `t ∈ reg.quiet ↔ ∀ z, ocCellDrift … t z = 0` of
`scalar_package_interior`). -/

@[expose] public noncomputable section

open Homogenization AVenhance

namespace AVRegularity

/-- `{t | 𝐮_m(t, y) = 0 ∀ y}` with `𝐮_m = ∇^⊥ψ` the velocity of the pulse stream `ψ` of level `m`.
-/
def ocQuietTimes (α q : ℝ) (Λ : ℕ) (ζ : ℝ → ℝ) (m : ℕ) : Set ℝ :=
  {t | ∀ y : Vec 2, streamVel (ocPulseStream α q Λ ζ m) t y = 0}

end AVRegularity
