/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Quality

/-! # Integral progressions do not enlarge the rational denominator -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

lemma affine_integral (p b : ℕ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (affineSub p b)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1 : ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1 : ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C (b : ℤ) + MvPolynomial.C (p : ℤ) * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = affineSub p b () := by
    simp [f, affineSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

lemma Gridded.progression (h : Gridded F e q r) (b : Fin p) :
    Gridded F e q (Transport.progression F.realification p b r) := by
  intro α i
  rw [Transport.progression, F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral p b.val α β).mul (h β i)

end Chowla.Transport
