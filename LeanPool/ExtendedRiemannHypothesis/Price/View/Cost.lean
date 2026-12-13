/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.Defs
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Price of tensors presented by views
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

/-- Price of the corresponding tensor. -/
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

/-- Price with the full central label, coefficients all one. A real number
when X nonempty; we use the dummy real value 0 if X empty.
We center automatically even if not done in the view argument. -/
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
