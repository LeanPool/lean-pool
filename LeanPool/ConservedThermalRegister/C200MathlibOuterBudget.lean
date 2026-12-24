/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200OuterBudgetCircuit
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Bundled polynomial for the charged native reader (full pinned cache only) -/
@[expose] public section
namespace C200.Protected.ArrayCore.FormalBudget
open Polynomial

/-- The actual bundled outer resource polynomial to add to the old three-task budget. -/
noncomputable def outerBudgetPolynomial (M : Nat) : Polynomial Nat :=
  interpret X C (· + ·) (· * ·) (· ^ ·) (Circuit.depthCap M)

/-- At any physical depth D the bundled polynomial has precisely the checked cap value. -/
theorem outerBudgetPolynomial_eval (M D : Nat) :
    (outerBudgetPolynomial M).eval D = originalDepthOuterCap M D := by
  exact (evaluation_commutes (X : Polynomial Nat) C (· + ·) (· * ·) (· ^ ·) (Polynomial.eval D) D
    (by simp) (by simp) (by simp) (by simp) (by
      simp) (Circuit.depthCap M)).trans (depthCap_exact M D)

end C200.Protected.ArrayCore.FormalBudget
end
