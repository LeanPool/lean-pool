/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Glue brownian halves -/

@[expose] public section

open Set NNReal
universe u v

namespace PathLaws

/-- Glue two one-sided paths at zero after centering each at its initial value. -/
noncomputable def glueBrownianHalves (p n : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) where
  toFun x := p (Real.toNNReal x) - p 0 + n (Real.toNNReal (-x)) - n 0
  continuous_toFun := by fun_prop

end PathLaws

end
