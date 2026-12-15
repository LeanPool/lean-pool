/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits027Data

/-! # Grouped residue orbits 027 single row 18

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

private theorem groupedResidueOrbits027Row18B00 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 0, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B01 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 1, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B02 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 2, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B03 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 3, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B04 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 4, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B05 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 5, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B06 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 6, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B07 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 7, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B08 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 8, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B09 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 9, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B10 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 10, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B11 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 11, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B12 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 12, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B13 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 13, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B14 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 14, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B15 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 15, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B16 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 16, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B17 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 17, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B18 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 18, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B19 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 19, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B20 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 20, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B21 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 21, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B22 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 22, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B23 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 23, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B24 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 24, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B25 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 25, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row18B26 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![18, 26, c] = true := by decide +kernel

theorem groupedResidueOrbits027Row18 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![18, b, c] = true :=
  by
  intro b
  fin_cases b
  · exact groupedResidueOrbits027Row18B00
  · exact groupedResidueOrbits027Row18B01
  · exact groupedResidueOrbits027Row18B02
  · exact groupedResidueOrbits027Row18B03
  · exact groupedResidueOrbits027Row18B04
  · exact groupedResidueOrbits027Row18B05
  · exact groupedResidueOrbits027Row18B06
  · exact groupedResidueOrbits027Row18B07
  · exact groupedResidueOrbits027Row18B08
  · exact groupedResidueOrbits027Row18B09
  · exact groupedResidueOrbits027Row18B10
  · exact groupedResidueOrbits027Row18B11
  · exact groupedResidueOrbits027Row18B12
  · exact groupedResidueOrbits027Row18B13
  · exact groupedResidueOrbits027Row18B14
  · exact groupedResidueOrbits027Row18B15
  · exact groupedResidueOrbits027Row18B16
  · exact groupedResidueOrbits027Row18B17
  · exact groupedResidueOrbits027Row18B18
  · exact groupedResidueOrbits027Row18B19
  · exact groupedResidueOrbits027Row18B20
  · exact groupedResidueOrbits027Row18B21
  · exact groupedResidueOrbits027Row18B22
  · exact groupedResidueOrbits027Row18B23
  · exact groupedResidueOrbits027Row18B24
  · exact groupedResidueOrbits027Row18B25
  · exact groupedResidueOrbits027Row18B26

end Freely290
