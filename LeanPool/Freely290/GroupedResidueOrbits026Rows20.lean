/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits026Data

/-! # Grouped residue orbits 026 rows 20

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem groupedResidueOrbits026Row20 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![20, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row21 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![21, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row22 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![22, b, c] = true := by decide +kernel
theorem groupedResidueOrbits026Row23 :
    ∀ b c : Fin 26, groupedResidueOrbits026OK ![23, b, c] = true := by decide +kernel

end Freely290
