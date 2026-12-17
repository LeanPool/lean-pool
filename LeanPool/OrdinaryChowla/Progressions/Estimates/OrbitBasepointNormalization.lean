/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.ScaledPolynomialDualBounds

/-! # Orbit Basepoint Normalization -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

/-- Polynomial orbit with constant value equal to the prescribed group element. -/
noncomputable def constantPolynomialOrbit (a : F.Group) : F.PolynomialOrbit w :=
  F.adaptedBCHToOrbit w (F.adaptedConstantGroupHom w a)

theorem polynomialOrbitEval_constant (a : F.Group) (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.constantPolynomialOrbit w a) = a := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ)) (monomial 0 a.coord) = a.coord
  rw [eval_monomial, Finsupp.prod_zero_index, one_smul]

/-- Multiply the orbit on either side by constant orbits to normalize the base point. -/
noncomputable def normalizePolynomialOrbit (g : F.PolynomialOrbit w) (a γ : F.Group) :
    F.PolynomialOrbit w :=
  F.constantPolynomialOrbit w a⁻¹ * g * F.constantPolynomialOrbit w γ⁻¹

theorem normalizePolynomialOrbit_eval (g : F.PolynomialOrbit w) (a γ : F.Group)
    (x : σ → ℤ) :
    F.polynomialOrbitEval w x (F.normalizePolynomialOrbit w g a γ) =
      a⁻¹ * F.polynomialOrbitEval w x g * γ⁻¹ := by
  simp only [normalizePolynomialOrbit, map_mul, polynomialOrbitEval_constant]

theorem normalizePolynomialOrbit_zero (g : F.PolynomialOrbit w) (a γ : F.Group)
    (hg : F.polynomialOrbitEval w 0 g = a * γ) :
    F.polynomialOrbitEval w 0 (F.normalizePolynomialOrbit w g a γ) = 1 := by
  rw [normalizePolynomialOrbit_eval, hg]
  simp

end Erdos3.NilpotentLieFiltration

end

end OAI
