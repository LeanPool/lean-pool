/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots

/-! DRE8 §3. After fixing the second spinor and choosing an affine chart
away from finitely many directions, binary linear forms have the shape
uᵢ(X+sᵢ) with uᵢ ≠ 0 and all slopes distinct. -/

@[expose] public section


namespace A62U5.Verify
open Polynomial
open scoped BigOperators
variable {F : Type*} [Field F] [CharZero F] [Infinite F]

omit [Infinite F] in
theorem affinePowers_independent {n K : ℕ} (hn : n ≤ K + 1)
    (s w : Fin n → F) (hs : Function.Injective s)
    (h : ∑ i, C (w i) * (X + C (s i)) ^ K = 0) : w = 0 := by
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hs
  intro j
  have hj : (j:ℕ) ≤ K := by omega
  have hcoef := congrArg (fun p : F[X] => p.coeff (K-(j:ℕ))) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, coeff_zero,
    Nat.sub_sub_self hj] at hcoef
  simp only [← mul_assoc, ← Finset.sum_mul] at hcoef
  exact (mul_eq_zero.mp hcoef).resolve_right (Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.sub_le K (j:ℕ))).ne')

/-- No constant linear relation survives nonzero scalings of the representatives,
when stated as a pointwise function identity on the affine spinor line. -/
theorem scaledPowers_independent {n K : ℕ} (hn : n ≤ K + 1)
    (s u w : Fin n → F) (hs : Function.Injective s) (hu : ∀ i, u i ≠ 0)
    (h : ∀ x : F, ∑ i, w i * (u i * (x + s i))^K = 0) : w = 0 := by
  let v (i : Fin n) := w i * (u i)^K
  have hp : ∑ i, C (v i) * (X + C (s i))^K = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    simpa [Polynomial.eval_finsetSum, v, mul_pow, mul_assoc] using h x
  have hv := affinePowers_independent hn s v hs hp
  funext i
  exact (mul_eq_zero.mp (congrFun hv i)).resolve_right (pow_ne_zero _ (hu i))

/-- Four powers cannot obey the common-quotient equation with any constant.
For the manuscript K=2j≥4; this algebraic substatement needs only K≥3. -/
theorem four_no_constant {K : ℕ} (hK : 3 ≤ K) (s u : Fin 4 → F)
    (hs : Function.Injective s) (hu : ∀ i, u i ≠ 0) (c : F) :
    ¬ ∀ x : F, (u 3*(x+s 3))^K-(u 0*(x+s 0))^K =
      c*((u 2*(x+s 2))^K-(u 1*(x+s 1))^K) := by
  intro h
  let w : Fin 4 → F := ![-1,c,-c,1]
  have sumz (x : F) : ∑ i, w i * (u i*(x+s i))^K = 0 := by
    simp [Fin.sum_univ_succ,w]
    linear_combination h x
  have hz := scaledPowers_independent (by omega) s u w hs hu sumz
  have := congrFun hz 3
  simp [w] at this


end A62U5.Verify
