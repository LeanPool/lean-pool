/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Frozen definition `KAM.realHamiltonian`

KAM-dev recorded this statement on 2026-10-27 (statement draft v0.2). KAM-dev cites Pos01 p.
6.
-/

@[expose] public noncomputable section

namespace KAM

/-- The real Hamiltonian `H(θ, I) = h(I) + f(θ, I)` at real points, from complex `h` and `f`. -/
def realHamiltonian {n : ℕ} (h : (Fin n → ℂ) → ℂ) (f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (h (fun i => (z.2 i : ℂ)) + f (fun i => (z.1 i : ℂ), fun i => (z.2 i : ℂ))).re

end KAM

end
