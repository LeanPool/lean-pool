/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Has continuous paths -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- The condition that every sample path of a process is continuous. -/
def HasContinuousPaths {Ω : Type*} {E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) : Prop :=
  ∀ ω, Continuous (fun v => X v ω)

end PathLaws

end
