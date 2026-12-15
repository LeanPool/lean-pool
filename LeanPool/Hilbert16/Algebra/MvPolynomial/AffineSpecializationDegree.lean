/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Degree control for specialization to affine univariate polynomials.
The support argument supplies the specialization step in source §2.3, lines 224–227. -/

@[expose] public section

namespace MvPolynomial

/-- Substituting univariate polynomials of degree at most one does not increase total degree.
Source: the elementary monomial calculation underlying §2.3, lines 224–227.
Each substituted monomial has degree at most the sum of its exponents; taking a finite
sum cannot increase the maximum of these bounds. -/
theorem natDegree_eval₂_le_totalDegree {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (v : σ → Polynomial R)
    (hv : ∀ i, (v i).natDegree ≤ 1) :
    (p.eval₂ Polynomial.C v).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [eval₂_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [eval₂_monomial]
  apply (Polynomial.natDegree_mul_le).trans
  simp only [Polynomial.natDegree_C, zero_add]
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i hi
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))

end MvPolynomial
