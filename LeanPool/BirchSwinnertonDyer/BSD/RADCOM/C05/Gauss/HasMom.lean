/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Gauss.Defs

/-!
# Random variables with all moments

A property pairing well with `Pleasant`. Used for the grid volume law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
open MeasureTheory

/-- All moments finite; strongly measurable. -/
@[fun_prop]
structure HasMom {X E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E] [Zero E] (μ : Measure X) (f : X → E) : Prop where
  stronglyMeasurable : StronglyMeasurable f
  moments (n : ℕ) : Integrable (fun x ↦ (1 + dist (f x) 0) ^ n) μ

end OAI.NumberTheory.BSD.RADCOM.Gauss
