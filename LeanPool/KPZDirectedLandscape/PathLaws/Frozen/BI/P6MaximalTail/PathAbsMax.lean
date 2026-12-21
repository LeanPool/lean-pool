/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.NNReal.Basic

/-! # Path abs max -/

@[expose] public section

open Set

open scoped NNReal

namespace PathLaws

/-- The maximum absolute value of the path on `[0, T]`. -/
noncomputable def pathAbsMax
    (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) : ℝ :=
  ‖w.restrict (Icc 0 T)‖

end PathLaws

end
