/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Is airy sheet metric composition -/

@[expose] public section

namespace PathLaws.DL.Draft

/-- The condition that `Q` gives the attained max-plus composition of `S` and `T`. -/
def IsAirySheetMetricComposition (S T Q : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x z : ℝ, IsGreatest (Set.range fun y : ℝ => S (x, y) + T (y, z)) (Q (x, z))

end PathLaws.DL.Draft

end
