/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.PetalComparisonTree
public import LeanPool.OrdinaryChowla.Progressions.Estimates.PolarizedCoefficientPermutation

/-! # Real Multidegree Quotient Orbit -/

@[expose] public section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (I : LieIdeal ℚ L)

theorem realQuotientMultidegree_mem_layer (a : σ → ℕ) {x : ℝ ⊗[ℚ] L}
    (hx : x ∈ F.realification.layer a) :
    realificationLieHom (lieQuotientMap I) x ∈ (F.quotientMultidegree I).realification.layer a := by
  change realificationLieHom (lieQuotientMap I) x ∈
    ((F.layer a).map (lieQuotientMap I).toLinearMap).baseChange ℝ
  rw [realification_map]
  exact ⟨x, hx, rfl⟩

/-- Map of real groups induced by quotienting the multidegree algebra. -/
noncomputable def realQuotientMultidegreeMap :
    F.realification.Group →* (F.quotientMultidegree I).realification.Group :=
  realificationMap (hnil := F.ordinary.lowerCentralSeries_eq_bot)
    (hM := (F.quotientMultidegree I).ordinary.lowerCentralSeries_eq_bot) (lieQuotientMap I)

/-- Project a real polynomial orbit into the quotient multidegree filtration. -/
noncomputable def realQuotientMultidegreeOrbit (g : F.realification.PolynomialOrbit) :
    (F.quotientMultidegree I).realification.PolynomialOrbit :=
  (F.quotientMultidegree I).realification.polynomialOrbitOfLog
    (VectorPolynomial.map (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap
      (PolynomialOrbit.log F.realification g)) (by
        intro a
        rw [coefficients_map]
        exact F.realQuotientMultidegree_mem_layer I (fun i => a i)
          (PolynomialOrbit.adapted F.realification g a))

theorem realQuotientMultidegreeOrbit_eval (g : F.realification.PolynomialOrbit) (x : σ → ℤ) :
    (F.quotientMultidegree I).realification.polynomialOrbitEval x
      (F.realQuotientMultidegreeOrbit I g) =
      F.realQuotientMultidegreeMap I (F.realification.polynomialOrbitEval x g) := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => (x i : ℚ))
    (VectorPolynomial.map (realLieHomToRat (realificationLieHom (lieQuotientMap I))).toLinearMap
      (PolynomialOrbit.log F.realification g)) = _
  rw [eval_map]
  rfl

theorem realQuotientMultidegreeOrbit_zero (g : F.realification.PolynomialOrbit)
    (hg : F.realification.polynomialOrbitEval 0 g = 1) :
    (F.quotientMultidegree I).realification.polynomialOrbitEval 0 (F.realQuotientMultidegreeOrbit I
      g) = 1 := by
  rw [F.realQuotientMultidegreeOrbit_eval, hg, map_one]

end Erdos3.MultidegreeLieFiltration

end

end OAI
