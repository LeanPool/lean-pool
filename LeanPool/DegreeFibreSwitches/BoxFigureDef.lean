/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxDistanceDef

/-!
# The six labels in Figure 1 and a saturated alternative

In Figure 1 of Ogawa, Hara and Takemura (2013, p. 195), start at
the top and number the vertices clockwise. Label i in the figure
description is represented by i - 1 in Fin 6.
-/

@[expose] public section
namespace DegreeBox.Figure

/-- Unit capacities on the octahedron, zero on the pairs 14, 25, 36. -/
def box : Caps 6 := fun e =>
  if e ∈ ([(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)] :
    Graph 6) then 1 else 0

/-- Edges 16, 23, 45. -/
def first : Graph 6 := [(1,2),(3,4),(0,5)]

/-- Edges 12, 34, 56. -/
def second : Graph 6 := [(0,1),(2,3),(4,5)]

/-- Common edges 26 and 35 in the two printed states. -/
def printed : Graph 6 := [(1,5),(2,4)]

/-- Full triangle 13, 15, 35 giving the replacement states. -/
def saturated : Graph 6 := [(0,2),(0,4),(2,4)]

/-- Both states are allowed, their labelled degrees agree, and
    their full discrepancy is six. -/
def pairInBox (U : Graph 6) : Prop :=
  Fits box (U ++ first) ∧ Fits box (U ++ second) ∧
  Same (U ++ first) (U ++ second) ∧ full (U ++ first) (U ++ second) = 6

end DegreeBox.Figure
