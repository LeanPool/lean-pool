/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GroupedResidueOrbits016Rows00
public import LeanPool.Freely290.GroupedResidueOrbits016Rows04
public import LeanPool.Freely290.GroupedResidueOrbits016Rows08
public import LeanPool.Freely290.GroupedResidueOrbits016Rows12

/-! # Grouped residue orbits 016

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

theorem groupedResidueOrbits016Valid (r : Fin 3 → Fin 16) : groupedResidueOrbits016OK r = true := by
  have h : ![r 0,r 1,r 2] = r := by funext i; fin_cases i <;> rfl
  rw [←h]
  generalize r 0 = a
  fin_cases a
  · exact groupedResidueOrbits016Row0 _ _
  · exact groupedResidueOrbits016Row1 _ _
  · exact groupedResidueOrbits016Row2 _ _
  · exact groupedResidueOrbits016Row3 _ _
  · exact groupedResidueOrbits016Row4 _ _
  · exact groupedResidueOrbits016Row5 _ _
  · exact groupedResidueOrbits016Row6 _ _
  · exact groupedResidueOrbits016Row7 _ _
  · exact groupedResidueOrbits016Row8 _ _
  · exact groupedResidueOrbits016Row9 _ _
  · exact groupedResidueOrbits016Row10 _ _
  · exact groupedResidueOrbits016Row11 _ _
  · exact groupedResidueOrbits016Row12 _ _
  · exact groupedResidueOrbits016Row13 _ _
  · exact groupedResidueOrbits016Row14 _ _
  · exact groupedResidueOrbits016Row15 _ _
/-- The finite residue data for grouped residue orbits 016. -/
def groupedResidueOrbits016 : GroupedResidueOrbits 16 596 where
  representative := groupedResidueOrbits016Rep
  orbit := groupedResidueOrbits016Orbit
  scalar := groupedResidueOrbits016Unit
  unit r := (of_decide_eq_true (groupedResidueOrbits016Valid r)).1
  coord r := (of_decide_eq_true (groupedResidueOrbits016Valid r)).2

end Freely290
