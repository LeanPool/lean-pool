/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxFinal
public import LeanPool.DegreeFibreSwitches.BoxPrinted
public import LeanPool.DegreeFibreSwitches.BoxSaturated

/-! # The path in Figure 1 and a replacement disconnected pair -/

@[expose] public section
namespace DegreeBox.Figure

/-- Three legal switches join the printed states. With the full
    triangle in place of their common edges the states are disconnected. -/
theorem figure_one :
    pairInBox printed ∧
    (∃ P Q, Fits box P ∧ Fits box Q ∧ Switch (printed ++ first) P ∧
      Switch P Q ∧ Switch Q (printed ++ second)) ∧
    Reach (Fits box) (printed ++ first) (printed ++ second) ∧
    pairInBox saturated ∧ ¬ Reach (Fits box) (saturated ++ first) (saturated ++ second) := by
  refine ⟨actual_pair,⟨p,q,p_ok,q_ok,switch_one,switch_two,switch_three⟩,?_,
    altered_pair,blocked⟩
  exact .trans (.step actual_pair.1 p_ok switch_one)
    (.trans (.step p_ok q_ok switch_two) (.step q_ok actual_pair.2.1 switch_three))

end DegreeBox.Figure
