/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.LinearAlgebra.TensorProduct.Defs

/-! Tensor product induction with a separate zero case. -/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- An induction principle with separate cases for zero, pure tensors, and sums. -/
@[elab_as_elim]
theorem inductionWithZero {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (zero : motive 0) (tmul : ∀ x y, motive (x ⊗ₜ[R] y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  classical
  by_cases hz : z = 0
  · exact hz.symm ▸ zero
  · exact TensorProduct.inductionOn z tmul add

end TensorProduct
