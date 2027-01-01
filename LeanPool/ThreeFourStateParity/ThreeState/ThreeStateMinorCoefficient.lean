/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.ThreeStateRatePartition

/-! # Actual principal minors, cubic coefficients, and the C.2 finite input -/

@[expose] public section

noncomputable section
open Matrix Polynomial
open scoped BigOperators Norms.Operator

namespace C153.ThreeStateC1

/-- The sum of the three nonnegative parity diagonal magnitudes. -/
def diagonalTotal (m : PhysicalThree) : ℝ :=
  diagonalRate m 0 + diagonalRate m 1 + diagonalRate m 2

/-- The sum of the three signed two-by-two principal minors at parity. -/
def minorTotal (m : PhysicalThree) : ℝ :=
  principalMinor m 0 1 + principalMinor m 0 2 + principalMinor m 1 2

/-- The literal signed generator's trace and second characteristic
coefficient give the actual diagonal and principal-minor totals. -/
theorem parityGenerator_characteristic_expansion (m : PhysicalThree) :
    (parityGenerator m).charpoly =
      (X : ℂ[X]) ^ 3 + C (diagonalTotal m : ℂ) * X ^ 2 +
      C (minorTotal m : ℂ) * X - C (parityGenerator m).det := by
  let B := parityGenerator m
  have hd (i : Fin 3) : B.charmatrix i i = X + C (diagonalRate m i : ℂ) := by
    change (parityGenerator m).charmatrix i i = _
    rw [Matrix.charmatrix_apply_eq, parityGenerator_diag_rates, map_neg, sub_neg_eq_add]
  have hb {i j : Fin 3} (hij : i ≠ j) :
      B.charmatrix i j = -C (signedRate m i j : ℂ) := by
    change (parityGenerator m).charmatrix i j = _
    rw [Matrix.charmatrix_apply_ne _ _ _ hij, parityGenerator_offdiag_rates m hij]
  change B.charpoly = _
  rw [Matrix.charpoly, Matrix.det_fin_three B.charmatrix, Matrix.det_fin_three (parityGenerator m)]
  simp only [hd,
    hb (by decide : (0 : Fin 3) ≠ 1), hb (by decide : (0 : Fin 3) ≠ 2),
    hb (by decide : (1 : Fin 3) ≠ 0), hb (by decide : (1 : Fin 3) ≠ 2),
    hb (by decide : (2 : Fin 3) ≠ 0), hb (by decide : (2 : Fin 3) ≠ 1),
    parityGenerator_diag_rates,
    parityGenerator_offdiag_rates m (by decide : (0 : Fin 3) ≠ 1),
    parityGenerator_offdiag_rates m (by decide : (0 : Fin 3) ≠ 2),
    parityGenerator_offdiag_rates m (by decide : (1 : Fin 3) ≠ 0),
    parityGenerator_offdiag_rates m (by decide : (1 : Fin 3) ≠ 2),
    parityGenerator_offdiag_rates m (by decide : (2 : Fin 3) ≠ 0),
    parityGenerator_offdiag_rates m (by decide : (2 : Fin 3) ≠ 1),
    diagonalTotal, minorTotal, principalMinor, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, map_add, map_sub, map_mul, map_neg]
  ring

/-- Family of characteristic polynomials for the real/conjugate-pair branch
of C.1, with roots −v and −a±iβ. -/
def pairPolynomial (a β v : ℝ) : ℂ[X] :=
  ((X + C (a : ℂ)) ^ 2 + C ((β ^ 2 : ℝ) : ℂ)) * (X + C (v : ℂ))

private theorem pairPolynomial_expansion (a β v : ℝ) :
    pairPolynomial a β v =
      (X : ℂ[X]) ^ 3 + C ((v + 2 * a : ℝ) : ℂ) * X ^ 2 +
      C ((a ^ 2 + β ^ 2 + 2 * a * v : ℝ) : ℂ) * X +
      C (((a ^ 2 + β ^ 2) * v : ℝ) : ℂ) := by
  simp only [pairPolynomial, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Exact coefficient identities in (C.2). The occurrence of the
conjugate-pair branch is an explicit hypothesis for this lemma. -/
theorem coefficient_totals_of_pair (m : PhysicalThree) {a β v : ℝ}
    (hpair : (parityGenerator m).charpoly = pairPolynomial a β v) :
    diagonalTotal m = v + 2 * a ∧ minorTotal m = a ^ 2 + β ^ 2 + 2 * a * v := by
  rw [parityGenerator_characteristic_expansion, pairPolynomial_expansion] at hpair
  have ht := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hpair
  have hm := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpair
  norm_num only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    ite_true, ite_false, Nat.reduceEqDiff, zero_add, add_zero, sub_zero] at ht hm
  exact ⟨by exact_mod_cast ht, by exact_mod_cast hm⟩

/-- The weaker verified sector 7 still gives exactly the linear-in-trace
kind of bound required by the C.1 partition; no sharp sector is assumed.
For Re pair = −a in a bounded branch and largest d₀, each displayed
minor is at most 75a d₀. -/
theorem principal_minors_bounded_of_pair (m : PhysicalThree) {a β v : ℝ}
    (hpair : (parityGenerator m).charpoly = pairPolynomial a β v)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hβ : |β| ≤ 7 * a)
    (h01 : diagonalRate m 1 ≤ diagonalRate m 0)
    (h02 : diagonalRate m 2 ≤ diagonalRate m 0) :
    principalMinor m 0 1 ≤ 75 * a * diagonalRate m 0 ∧
      principalMinor m 0 2 ≤ 75 * a * diagonalRate m 0 ∧
      principalMinor m 1 2 ≤ 75 * a * diagonalRate m 0 := by
  obtain ⟨hdiag, hminor⟩ := coefficient_totals_of_pair m hpair
  have hsq := pow_le_pow_left₀ (abs_nonneg β) hβ 2
  rw [sq_abs] at hsq
  have hf : minorTotal m ≤ 25 * a * diagonalTotal m := by
    rw [hminor, hdiag]
    nlinarith [mul_nonneg ha hv]
  have hd : diagonalTotal m ≤ 3 * diagonalRate m 0 := by unfold diagonalTotal; linarith
  have hc := mul_le_mul_of_nonneg_left hd (show 0 ≤ 25 * a by positivity)
  have hs : minorTotal m ≤ 75 * a * diagonalRate m 0 := by nlinarith
  unfold minorTotal at hs
  have hp01 := principalMinor_nonneg m (by decide : (0 : Fin 3) ≠ 1)
  have hp02 := principalMinor_nonneg m (by decide : (0 : Fin 3) ≠ 2)
  have hp12 := principalMinor_nonneg m (by decide : (1 : Fin 3) ≠ 2)
  exact ⟨by linarith, by linarith, by linarith⟩

end C153.ThreeStateC1
