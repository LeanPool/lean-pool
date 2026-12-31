/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxFigureDef
public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxDistance

/-! # Verify both pairs and the three switches in the printed example -/

@[expose] public section
namespace DegreeBox.Figure

/-- First change 16,45 to 15,46. -/
def p : Graph 6 := [(0,4),(1,2),(1,5),(2,4),(3,5)]

/-- Next change 15,26 to 12,56. -/
def q : Graph 6 := [(0,1),(1,2),(2,4),(3,5),(4,5)]

theorem switch_one : Switch (printed ++ first) p := by
  refine ⟨0,5,3,4,[(1,2),(1,5),(2,4)],?_,?_,?_⟩ <;> decide

theorem switch_two : Switch p q := by
  refine ⟨0,4,5,1,[(1,2),(2,4),(3,5)],?_,?_,?_⟩ <;> decide

/-- Finally change 23,46 to 26,34. -/
theorem switch_three : Switch q (printed ++ second) := by
  refine ⟨1,2,3,5,[(0,1),(2,4),(4,5)],?_,?_,?_⟩ <;> decide

theorem p_ok : Fits box p := by
  unfold Fits Clean
  simp only [Prod.forall]
  decide

theorem q_ok : Fits box q := by
  unfold Fits Clean
  simp only [Prod.forall]
  decide

private theorem pair_proof (U : Graph 6)
    (x : Fits box (U ++ first)) (y : Fits box (U ++ second)) : pairInBox U := by
  have d : Apart first second := by unfold Apart; simp [first, second]
  have s : Same first second := by unfold Same; decide
  exact ⟨x,y,same_append U s,full_of_apart (List.Perm.refl _) (List.Perm.refl _) d⟩

theorem actual_pair : pairInBox printed := by
  apply pair_proof <;> unfold Fits Clean <;> simp only [Prod.forall] <;> decide

theorem altered_pair : pairInBox saturated := by
  apply pair_proof <;> unfold Fits Clean <;> simp only [Prod.forall] <;> decide

end DegreeBox.Figure
