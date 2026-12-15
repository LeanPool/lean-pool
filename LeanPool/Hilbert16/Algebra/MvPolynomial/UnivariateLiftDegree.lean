/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Total degree of a univariate coordinate lift

Elementary polynomial algebra used in §2.2, lines 199–203 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`: regarding a univariate polynomial
as a polynomial in one of several variables does not increase its degree.
-/

@[expose] public section

namespace MvPolynomial

/-- A univariate coordinate lift has total degree at most the original natural degree.
Source: the support calculation underlying §2.2, lines 199–203 of the source TeX.
Proof: expand the polynomial over its support. Each summand is a constant times `X i ^ n`,
with total degree at most `n`. Every support index is at most `p.natDegree`, and the total
degree of a finite sum is bounded by a common bound for its summands. -/
theorem totalDegree_univariateLift_le {R σ : Type*} [CommSemiring R] [Nontrivial R]
    (p : Polynomial R) (i : σ) :
    (p.eval₂ C (X i)).totalDegree ≤ p.natDegree := by
  classical
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply totalDegree_finsetSum_le
  intro n hn
  calc
    (C (p.coeff n) * X i ^ n).totalDegree ≤ (C (p.coeff n)).totalDegree +
        (X i ^ n : MvPolynomial σ R).totalDegree := totalDegree_mul _ _
    _ = n := by simp
    _ ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

end MvPolynomial
