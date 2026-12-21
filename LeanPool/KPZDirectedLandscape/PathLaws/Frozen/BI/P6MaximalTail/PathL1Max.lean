/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Data.Fintype.BigOperators

/-! # Path L1 max -/

@[expose] public section

open Set

open scoped NNReal

namespace PathLaws

/-- The sum of the maximum absolute values of the shifted coordinate paths on `[0, T]`. -/
noncomputable def pathL1Max
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) : ℝ :=
  sSup ((fun u : ℝ≥0 => ∑ i, |x i + w i u|) '' Icc 0 T)

end PathLaws

end
