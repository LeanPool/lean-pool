/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Restrict to window -/

@[expose] public section

open Set
open scoped Topology

namespace PathLaws.WholeLine

/-- Restrict a continuous path to the compact interval `[-m, m]`. -/
def restrictToWindow {E : Type*} [TopologicalSpace E] (m : ℕ)
    (f : C(ℝ, E)) : C(Icc (-(m : ℝ)) (m : ℝ), E) :=
  f.comp ⟨Subtype.val, continuous_subtype_val⟩

end PathLaws.WholeLine

end
