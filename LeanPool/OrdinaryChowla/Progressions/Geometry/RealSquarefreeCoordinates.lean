/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedMultidegree

/-! # Real Squarefree Coordinates -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

/-- Represent a realified squarefree polynomial by its family of realified coefficients. -/
noncomputable def realSquarefreePolynomialEquiv :
    (ℝ ⊗[ℚ] SquarefreePolynomial ι L) ≃ₗ[ℝ] (SquarefreeIndex ι → ℝ ⊗[ℚ] L) := by
  classical
  exact ((squarefreePolynomialEquiv (ι := ι) (L := L)).baseChange ℚ ℝ _ _).trans
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : SquarefreeIndex ι => L))

theorem realSquarefreePolynomialEquiv_tmul (r : ℝ) (x : SquarefreePolynomial ι L)
    (c : SquarefreeIndex ι) :
    realSquarefreePolynomialEquiv (r ⊗ₜ[ℚ] x) c = r ⊗ₜ[ℚ] squarefreePolynomialEquiv x c := rfl

theorem realSquarefreeMonomial_self (a : SquarefreeIndex ι) (x : ℝ ⊗[ℚ] L) :
    realSquarefreePolynomialEquiv ((squarefreeMonomial a).baseChange ℝ x) a = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, realSquarefreePolynomialEquiv_tmul,
      squarefreePolynomialEquiv_monomial_self]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem realSquarefreeMonomial_ne (a c : SquarefreeIndex ι) (hac : a ≠ c) (x : ℝ ⊗[ℚ] L) :
    realSquarefreePolynomialEquiv ((squarefreeMonomial a).baseChange ℝ x) c = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, realSquarefreePolynomialEquiv_tmul,
      squarefreePolynomialEquiv_monomial_ne a c hac, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]

end Erdos3

end

end OAI
