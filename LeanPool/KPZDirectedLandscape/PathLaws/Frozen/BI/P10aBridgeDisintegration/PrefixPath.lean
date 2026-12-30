/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Prefix path -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- Restrict a path on `[0, T]` to the initial interval `[0, a]`. -/
def prefixPath {T a : ℝ≥0} (ha : a ≤ T)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) : C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) :=
  ⟨fun u => X ⟨u.val, u.property.1,
      u.property.2.trans (show (a : ℝ) ≤ (T : ℝ) from ha)⟩,
    by fun_prop⟩

end PathLaws

end
