/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.MaximalStep.Basic

/-!
# Affine generating functions (shared definition)

The affine-in-action generating function `p11Affine`, shared by `MaximalStep/HomologicalBracket` and
`MaximalStep/AffineFlowBasic`, which both use this definition.
-/

@[expose] public noncomputable section

open scoped BigOperators
namespace KAM.Planetary

/-- Affine generating function in the existing Hamiltonian carrier. -/
def p11Affine {n : ℕ} (p0 : P11CVec n → ℂ) (p1 : P11CVec n → P11CVec n)
    (z : P11Phase n) : ℂ := p0 z.1+∑ i, p1 z.1 i*z.2 i

end KAM.Planetary
