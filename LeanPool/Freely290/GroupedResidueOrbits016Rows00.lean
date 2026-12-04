/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits016Data

/-! # Grouped residue orbits 016 rows 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem groupedResidueOrbits016Row0 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![0, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row1 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![1, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row2 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![2, b, c] = true := by decide +kernel
theorem groupedResidueOrbits016Row3 :
    ∀ b c : Fin 16, groupedResidueOrbits016OK ![3, b, c] = true := by decide +kernel

end Freely290
