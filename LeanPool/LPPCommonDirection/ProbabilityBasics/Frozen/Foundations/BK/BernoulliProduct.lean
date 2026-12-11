/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Topology.UnitInterval

/-!
# Bernoulli product

Independent coordinates with `P[ω_i = 1] = p i`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityBasics.BK

variable {n : ℕ}

/-- Independent coordinates with `P[ω_i = 1] = p i`. -/
noncomputable def bernoulliProduct (p : Fin n → unitInterval) : Measure (Fin n → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false (p i)

end ProbabilityBasics.BK
