/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.GeometryDefs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Relative Gaussian law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR ProbabilityTheory

/-- Centered Gaussian relative displacement. -/
def RelativeGaussian {X : Type*} [WBT X] (x y : X) : Prop :=
  ∀ s, call x y s =
    ∫ t, max (t - s) 0 ∂gaussianReal 0 (Real.toNNReal (dist x y ^ 2))

end OAI.NumberTheory.HeckeWeil.G
