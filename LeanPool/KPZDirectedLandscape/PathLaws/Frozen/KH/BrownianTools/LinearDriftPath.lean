/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Linear drift path -/

@[expose] public section

open Set
universe u v

namespace PathLaws

/-- The continuous real path with constant slope `m` and value zero at the origin. -/
noncomputable def linearDriftPath (m : ℝ) : C(ℝ, ℝ) where
  toFun x := m * x
  continuous_toFun := continuous_const.mul continuous_id

end PathLaws

end
