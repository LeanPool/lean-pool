/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits016Data

/-! # Grouped residue orbits 016 rows 08

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem groupedResidueOrbits016Row8 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![8, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row9 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![9, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row10 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![10, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row11 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![11, b, c] = true := by decide +kernel

end Freely290
