/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits027Data

/-! # Grouped residue orbits 027 rows 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

theorem groupedResidueOrbits027Row0 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![0, b, c] = true := by decide +kernel
theorem groupedResidueOrbits027Row1 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![1, b, c] = true := by decide +kernel
theorem groupedResidueOrbits027Row2 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![2, b, c] = true := by decide +kernel
theorem groupedResidueOrbits027Row3 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![3, b, c] = true := by decide +kernel

end Freely290
