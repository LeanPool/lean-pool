/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Frozen definition `KAM.hamiltonianVectorField`

KAM-dev recorded this statement on 2026-10-27 (statement draft v0.2). KAM-dev cites HL19 Rem.
2.1.
-/

@[expose] public noncomputable section

namespace KAM

/-- The Hamiltonian vector field `X_H = (∂_I H, -∂_θ H)` of a real function `H(θ, I)` on `ℝⁿ × ℝⁿ`,
for the standard symplectic form `Σ dIᵢ ∧ dθᵢ` (HL19 Rem. 2.1). -/
def hamiltonianVectorField {n : ℕ} (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => fderiv ℝ H z (0, Pi.single i 1), fun i => -fderiv ℝ H z (Pi.single i 1, 0))

end KAM

end
