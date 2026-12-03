/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits027Data

/-! # Grouped residue orbits 027 single row 19

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

private theorem groupedResidueOrbits027Row19B00 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 0, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B01 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 1, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B02 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 2, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B03 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 3, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B04 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 4, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B05 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 5, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B06 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 6, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B07 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 7, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B08 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 8, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B09 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 9, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B10 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 10, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B11 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 11, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B12 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 12, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B13 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 13, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B14 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 14, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B15 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 15, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B16 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 16, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B17 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 17, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B18 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 18, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B19 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 19, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B20 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 20, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B21 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 21, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B22 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 22, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B23 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 23, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B24 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 24, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B25 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 25, c] = true := by decide +kernel
private theorem groupedResidueOrbits027Row19B26 :
    ∀ c : Fin 27, groupedResidueOrbits027OK ![19, 26, c] = true := by decide +kernel

theorem groupedResidueOrbits027Row19 :
    ∀ b c : Fin 27, groupedResidueOrbits027OK ![19, b, c] = true :=
  by
  intro b
  fin_cases b
  · exact groupedResidueOrbits027Row19B00
  · exact groupedResidueOrbits027Row19B01
  · exact groupedResidueOrbits027Row19B02
  · exact groupedResidueOrbits027Row19B03
  · exact groupedResidueOrbits027Row19B04
  · exact groupedResidueOrbits027Row19B05
  · exact groupedResidueOrbits027Row19B06
  · exact groupedResidueOrbits027Row19B07
  · exact groupedResidueOrbits027Row19B08
  · exact groupedResidueOrbits027Row19B09
  · exact groupedResidueOrbits027Row19B10
  · exact groupedResidueOrbits027Row19B11
  · exact groupedResidueOrbits027Row19B12
  · exact groupedResidueOrbits027Row19B13
  · exact groupedResidueOrbits027Row19B14
  · exact groupedResidueOrbits027Row19B15
  · exact groupedResidueOrbits027Row19B16
  · exact groupedResidueOrbits027Row19B17
  · exact groupedResidueOrbits027Row19B18
  · exact groupedResidueOrbits027Row19B19
  · exact groupedResidueOrbits027Row19B20
  · exact groupedResidueOrbits027Row19B21
  · exact groupedResidueOrbits027Row19B22
  · exact groupedResidueOrbits027Row19B23
  · exact groupedResidueOrbits027Row19B24
  · exact groupedResidueOrbits027Row19B25
  · exact groupedResidueOrbits027Row19B26

end Freely290
