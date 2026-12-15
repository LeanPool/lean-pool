/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Diophantine.Basic
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsDiophantine

/-!
# The coefficient-level Diophantine condition is the frozen one

`KAM.Diophantine.Condition ω γ τ` (used by the coefficient infrastructure) and the frozen
definition `KAM.IsDiophantine γ τ ω` (used by the frozen statements) are the same proposition,
with the arguments in a different order. Downstream proofs transport between them with these
lemmas rather than by unfolding.
-/

@[expose] public section

namespace KAM.Diophantine

variable {n : ℕ}

/-- The coefficient-level Diophantine condition is the frozen `KAM.IsDiophantine`. -/
theorem condition_iff_isDiophantine (ω : Fin n → ℝ) (γ τ : ℝ) :
    Condition ω γ τ ↔ KAM.IsDiophantine γ τ ω :=
  Iff.rfl

alias ⟨Condition.isDiophantine, _root_.KAM.IsDiophantine.condition⟩ :=
  condition_iff_isDiophantine

end KAM.Diophantine

end
