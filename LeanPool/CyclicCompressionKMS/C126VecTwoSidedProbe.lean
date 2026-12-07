/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
C126 / 017a: standalone vectorization orientation probe.
No C126 proof import. Focused ordinary vectorization probe; see saved compiler receipts.
The one exact target tests the plain transpose in the first Kronecker factor (the right-action
multiplier).
-/

@[expose] public section

noncomputable section
open scoped Matrix Kronecker

namespace C126VecTwoSidedProbe

variable {N : Type*} [Fintype N]
variable {R : Type*} [CommSemiring R]

/- Explicit column-stacking orientation, by the installed definition. -/
omit [Fintype N] [CommSemiring R] in
theorem vec_orientation (T : Matrix N N R) (a b : N) :
    Matrix.vec T (b, a) = T a b := rfl

/-- Mathlib's `vec T (b,a) = T a b`. The right action `T ↦ T*B` therefore
uses the PLAIN transpose `Bᵀ` in Kronecker coordinates. -/
def twoSided (S B : Matrix N N R) : Matrix (N × N) (N × N) R :=
  Bᵀ ⊗ₖ S

theorem vec_two_sided (S B T : Matrix N N R) :
    twoSided S B *ᵥ Matrix.vec T = Matrix.vec (S * T * B) := by
  simpa only [twoSided, Matrix.transpose_transpose] using
    (Matrix.kronecker_mulVec_vec S T Bᵀ)

end C126VecTwoSidedProbe
