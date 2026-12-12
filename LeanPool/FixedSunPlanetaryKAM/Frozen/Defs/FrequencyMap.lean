/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Frozen definition `KAM.frequencyMap`

KAM-dev recorded this statement on 2026-10-27 (statement draft v0.2). KAM-dev cites Pos01 p. 6
and ruling Q5.
-/

@[expose] public noncomputable section

namespace KAM

/-- The frequency map `∇h(I)` of an integrable Hamiltonian `h`, given as a function on `ℂⁿ` that is
real on real points: the real gradient of `I ↦ Re h(I)` at a real point `I`. -/
def frequencyMap {n : ℕ} (h : (Fin n → ℂ) → ℂ) (I : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ (fun J : Fin n → ℝ => (h fun j => (J j : ℂ)).re) I (Pi.single i 1)

end KAM

end
