/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits026Data

/-! # Grouped residue orbits 026 rows 16

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem groupedResidueOrbits026Row16 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![16, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row17 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![17, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row18 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![18, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row19 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![19, b, c] = true := by decide +kernel

end Freely290
