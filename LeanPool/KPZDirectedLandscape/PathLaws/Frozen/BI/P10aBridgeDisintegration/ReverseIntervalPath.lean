/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Reverse interval path -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Reverse time on `[s, t]` by reflecting about its midpoint. -/
def reverseIntervalPath (s t : ℝ)
    (X : C(↥(Set.Icc s t), ℝ)) :
    C(↥(Set.Icc s t), ℝ) :=
  ⟨fun u => X ⟨s + t - u.val, by
      constructor <;> linarith [u.property.1, u.property.2]⟩,
    by fun_prop⟩

end PathLaws

end
