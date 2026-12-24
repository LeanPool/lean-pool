/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeCoveredCommonFactorization

/-! # Polynomial Orbit Log Sum -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s} {w : σ → ℕ}

/-- Polynomial orbit whose logarithm is the sum of the logarithms of `g` and `h`. -/
noncomputable def PolynomialOrbit.logSum (g h : F.PolynomialOrbit w) : F.PolynomialOrbit w :=
  ⟨⟨g.log + h.log⟩, (F.adaptedLieSubalgebra w).add_mem g.property h.property⟩

@[simp] theorem PolynomialOrbit.logSum_log (g h : F.PolynomialOrbit w) :
    (g.logSum h).log = g.log + h.log := rfl

theorem PolynomialOrbit.logSum_normalized (g h : F.PolynomialOrbit w)
    (hg : F.polynomialOrbitEval w 0 g = 1) (hh : F.polynomialOrbitEval w 0 h = 1) :
    F.polynomialOrbitEval w 0 (g.logSum h) = 1 := by
  rw [F.polynomialOrbitEval_zero_iff_coefficient_zero] at hg hh ⊢
  simp only [logSum_log, map_add, Finsupp.add_apply, hg, hh, add_zero]

end Erdos3.NilpotentLieFiltration

end

end OAI
