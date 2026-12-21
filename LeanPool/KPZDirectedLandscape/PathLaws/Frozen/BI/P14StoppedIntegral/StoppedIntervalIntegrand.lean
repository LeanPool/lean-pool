/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Stopped interval integrand -/

@[expose] public section

namespace PathLaws

open Set
open scoped NNReal

/-- The integrand restricted samplewise to the stochastic interval between the stopping times. -/
noncomputable def stoppedIntervalIntegrand
    {Ω : Type*} {T : ℝ≥0} (H : ℝ≥0 → Ω → ℝ)
    (σ τ : Ω → Set.Iic T) (v : ℝ≥0) (ω : Ω) : ℝ :=
  if (σ ω).val < v ∧ v ≤ (τ ω).val then H v ω else 0

end PathLaws

end
