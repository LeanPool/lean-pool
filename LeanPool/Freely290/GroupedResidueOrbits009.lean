/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits009Rows00
public import LeanPool.Freely290.GroupedResidueOrbits009Rows04
public import LeanPool.Freely290.GroupedResidueOrbits009Rows08

/-! # Grouped residue orbits 009

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

theorem groupedResidueOrbits009Valid (r : Fin 3 → Fin 9) : groupedResidueOrbits009OK r = true := by
  have h : ![r 0,r 1,r 2] = r := by funext i; fin_cases i <;> rfl
  rw [←h]
  generalize r 0 = a
  fin_cases a
  · exact groupedResidueOrbits009Row0 _ _
  · exact groupedResidueOrbits009Row1 _ _
  · exact groupedResidueOrbits009Row2 _ _
  · exact groupedResidueOrbits009Row3 _ _
  · exact groupedResidueOrbits009Row4 _ _
  · exact groupedResidueOrbits009Row5 _ _
  · exact groupedResidueOrbits009Row6 _ _
  · exact groupedResidueOrbits009Row7 _ _
  · exact groupedResidueOrbits009Row8 _ _
/-- The finite residue data for grouped residue orbits 009. -/
def groupedResidueOrbits009 : GroupedResidueOrbits 9 131 where
  representative := groupedResidueOrbits009Rep
  orbit := groupedResidueOrbits009Orbit
  scalar := groupedResidueOrbits009Unit
  unit r := (of_decide_eq_true (groupedResidueOrbits009Valid r)).1
  coord r := (of_decide_eq_true (groupedResidueOrbits009Valid r)).2

end Freely290
