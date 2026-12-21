/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Polynomial.ExtendedPolynomialValues

/-! # Vector Polynomial Support Bracket -/

@[expose] public section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem coefficientSupport_lie {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {S T U : Set (σ →₀ ℕ)} (hST : ∀ a ∈ S, ∀ b ∈ T, a + b ∈ U)
    {p q : VectorPolynomial σ R L}
    (hp : p ∈ coefficientSupport S) (hq : q ∈ coefficientSupport T) :
    ⁅p, q⁆ ∈ coefficientSupport U := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum]
  apply (coefficientSupport U).sum_mem
  intro a ha
  apply (coefficientSupport U).sum_mem
  intro b hb
  rw [lie_monomial]
  apply monomial_mem_coefficientSupport
  apply hST
  · by_contra h
    exact (Finsupp.mem_support_iff.mp ha) (hp a h)
  · by_contra h
    exact (Finsupp.mem_support_iff.mp hb) (hq b h)

end Erdos3.VectorPolynomial

end

end OAI
