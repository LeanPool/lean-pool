/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174RealPolynomialFactor
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-!
# Nonnegative trigonometric polynomial factorization

The shifted polynomial representation of a degree-bounded trigonometric
polynomial on the unit circle admits a scalar Fejér–Riesz factorization.
-/

@[expose] public section

noncomputable section

namespace C174CircleFactor

open Polynomial
open scoped BigOperators ComplexConjugate

/-- A trigonometric polynomial of degree at most d, represented on the unit
circle by shifting the Laurent powers by d. The ordinary polynomial has
degree at most twice d, so undoing the shift gives exactly powers -d to d. -/
def CircleTrigDegreeLE (d : ℕ) (f : ℂ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2 * d ∧
    ∀ z : ℂ, ‖z‖ = 1 → p.eval z = z ^ d * (f z : ℂ)

/-- The numerator when a degree-bounded polynomial is evaluated at a
quotient of two affine polynomials. -/
private def homogeneousSubstitution (d : ℕ) (p a b : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (a ^ k * b ^ (d - k))

private theorem degree_homogeneousSubstitution (d : ℕ) (p a b : ℂ[X])
    (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) :
    (homogeneousSubstitution d p a b).natDegree ≤ d := by
  unfold homogeneousSubstitution
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_mul_le_of_le
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k ha))
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - k) hb))
    |>.trans (Nat.add_sub_of_le hk').le

private theorem eval_homogeneousSubstitution (d : ℕ) (p a b : ℂ[X])
    (hp : p.natDegree ≤ d) (z : ℂ) (hb : b.eval z ≠ 0) :
    (homogeneousSubstitution d p a b).eval z =
      p.eval (a.eval z / b.eval z) * b.eval z ^ d := by
  rw [homogeneousSubstitution, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, div_pow]
  have hs : b.eval z ^ d = b.eval z ^ k * b.eval z ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  rw [hs]
  field_simp

private def realCoefficients (d : ℕ) (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k).re * X ^ k

private theorem degree_realCoefficients (d : ℕ) (p : ℂ[X]) :
    (realCoefficients d p).natDegree ≤ d := by
  unfold realCoefficients
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem eval_realCoefficients (d : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ d) (x : ℝ) :
    (realCoefficients d p).eval x = (p.eval (x : ℂ)).re := by
  rw [realCoefficients, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd),
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [← Complex.ofReal_pow, Complex.mul_re]

private def cayley (x : ℝ) : ℂ := ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)

private theorem cayley_denom_ne (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp at h'

private theorem two_I_ne : (2 : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (by norm_num) Complex.I_ne_zero

private theorem cayley_conj_denom (x : ℝ) :
    conj ((x : ℂ) + Complex.I) = (x : ℂ) - Complex.I := by
  simp [sub_eq_add_neg]

private theorem norm_cayley (x : ℝ) : ‖cayley x‖ = 1 := by
  rw [cayley, norm_div, ← cayley_conj_denom, Complex.norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (cayley_denom_ne x)

private theorem cayley_injective : Function.Injective cayley := by
  intro x y hxy
  have he := (div_eq_div_iff (cayley_denom_ne x) (cayley_denom_ne y)).mp hxy
  have h : ((x : ℂ) - (y : ℂ)) * (2 * Complex.I) = 0 := by
    linear_combination he
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right two_I_ne))

private theorem eval_shiftedSq (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (p * (p.map (starRingEnd ℂ)).reflect d).eval z =
      z ^ d * (‖p.eval z‖ ^ 2 : ℝ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hInv : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right (by simp [Complex.mul_conj', hz])
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d (p.map (starRingEnd ℂ))
    (natDegree_map_le.trans hp)
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at h
  have he : ((p.map (starRingEnd ℂ)).reflect d).eval z = conj (p.eval z) * z ^ d := by
    rw [hInv, eval_map_apply] at h
    calc
      _ = (((p.map (starRingEnd ℂ)).reflect d).eval z * (z ^ d)⁻¹) * z ^ d := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz0), mul_one]
      _ = _ := by rw [h]
  rw [eval_mul, he, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, mul_comm]

/-- A squared polynomial modulus gives a nonnegative trigonometric
polynomial at the same degree on the full unit circle. -/
theorem circleTrigDegreeLE_sq_norm (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    CircleTrigDegreeLE d (fun z => ‖p.eval z‖ ^ 2) := by
  refine ⟨p * (p.map (starRingEnd ℂ)).reflect d, ?_, eval_shiftedSq d p hp⟩
  have hr : ((p.map (starRingEnd ℂ)).reflect d).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl (natDegree_map_le.trans hp))
  exact natDegree_mul_le.trans (by omega)

/-- Scalar Darboux or Fejér--Riesz factorization in the form needed by
the finite C174 Gram construction. This includes zeros on the unit circle. -/
theorem circle_nonnegative_polynomial_factor (d : ℕ) (f : ℂ → ℝ)
    (hf : CircleTrigDegreeLE d f) (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ z : ℂ, ‖z‖ = 1 → f z = ‖q.eval z‖ ^ 2 := by
  obtain ⟨p, hdp, hp⟩ := hf
  let a : ℂ[X] := X - C Complex.I
  let b : ℂ[X] := X + C Complex.I
  let s : ℂ[X] := homogeneousSubstitution (2 * d) p a b
  let t : ℝ[X] := realCoefficients (2 * d) s
  have hds : s.natDegree ≤ 2 * d :=
    degree_homogeneousSubstitution _ _ _ _ (by simp [a]) (by simp [b])
  have ht (x : ℝ) : t.eval x = f (cayley x) * (‖(x : ℂ) + Complex.I‖ ^ 2) ^ d := by
    have hs := eval_homogeneousSubstitution (2 * d) p a b hdp (x : ℂ)
      (by simpa [b] using cayley_denom_ne x)
    have hs' : s.eval (x : ℂ) = p.eval (cayley x) * ((x : ℂ) + Complex.I) ^ (2 * d) := by
      simpa [a, b, s, cayley] using hs
    have hP : p.eval (cayley x) = cayley x ^ d * (f (cayley x) : ℂ) := hp _ (norm_cayley x)
    have hprod : cayley x * ((x : ℂ) + Complex.I) ^ 2 =
        (‖(x : ℂ) + Complex.I‖ ^ 2 : ℝ) := by
      calc
        _ = ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) := by
          rw [cayley, pow_two, ← mul_assoc, div_mul_cancel₀ _ (cayley_denom_ne x)]
        _ = _ := by
          rw [← cayley_conj_denom, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    dsimp only [t]
    rw [eval_realCoefficients (2 * d) s hds, hs', hP, pow_mul]
    calc
      _ = (((cayley x * ((x : ℂ) + Complex.I) ^ 2) ^ d) * (f (cayley x) : ℂ)).re := by
        rw [mul_pow]
        exact congrArg Complex.re (mul_right_comm _ _ _)
      _ = _ := by
        rw [hprod, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  obtain ⟨q, hdq, hq⟩ := C174RealPolynomialFactor.real_nonnegative_polynomial_factor d t
    (degree_realCoefficients _ _) (fun x => by
      rw [ht]
      exact mul_nonneg (hn _ (norm_cayley x)) (pow_nonneg (sq_nonneg _) _))
  let u : ℂ[X] := C Complex.I * (1 + X)
  let v : ℂ[X] := 1 - X
  let Q : ℂ[X] := C ((2 * Complex.I)⁻¹ ^ d) * homogeneousSubstitution d q u v
  have hu : u.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) (by simp))
  have hv : v.natDegree ≤ 1 :=
    (natDegree_sub_le (1 : ℂ[X]) X).trans (by simp)
  have hDQ : Q.natDegree ≤ d := (natDegree_C_mul_le _ _).trans
    (degree_homogeneousSubstitution _ _ _ _ hu hv)
  have hC (x : ℝ) : f (cayley x) = ‖Q.eval (cayley x)‖ ^ 2 := by
    have hd := cayley_denom_ne x
    have hv' : v.eval (cayley x) = (2 * Complex.I) / ((x : ℂ) + Complex.I) := by
      simp only [v, eval_sub, eval_one, eval_X, cayley]
      field_simp [hd]
      ring
    have huv : u.eval (cayley x) / v.eval (cayley x) = (x : ℂ) := by
      rw [hv']
      simp only [u, eval_mul, eval_C, eval_add, eval_one, eval_X, cayley]
      field_simp [hd, two_I_ne, Complex.I_ne_zero]
      ring
    have hQ : Q.eval (cayley x) * ((x : ℂ) + Complex.I) ^ d = q.eval (x : ℂ) := by
      have h0 : v.eval (cayley x) ≠ 0 := by rw [hv']; exact div_ne_zero two_I_ne hd
      dsimp only [Q]
      rw [eval_mul, eval_C, eval_homogeneousSubstitution d q u v hdq _ h0, huv, hv']
      rw [div_pow, inv_pow]
      field_simp [hd, two_I_ne]
    have hnorm : ‖Q.eval (cayley x)‖ ^ 2 * (‖(x : ℂ) + Complex.I‖ ^ 2) ^ d =
        ‖q.eval (x : ℂ)‖ ^ 2 := by
      have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) hQ
      simpa only [norm_mul, mul_pow, norm_pow, ← pow_mul, Nat.mul_comm d 2] using h
    apply mul_right_cancel₀ (pow_ne_zero d (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)))
    exact (ht x).symm.trans ((hq x).trans hnorm.symm)
  let P : ℂ[X] := Q * (Q.map (starRingEnd ℂ)).reflect d
  have heq : p = P := by
    apply p.eq_of_infinite_eval_eq P
    apply (Set.infinite_range_of_injective cayley_injective).mono
    rintro _ ⟨x, rfl⟩
    change p.eval (cayley x) = (Q * (Q.map (starRingEnd ℂ)).reflect d).eval (cayley x)
    rw [hp _ (norm_cayley x), eval_shiftedSq d Q hDQ _ (norm_cayley x), hC x]
  refine ⟨Q, hDQ, fun z hz => ?_⟩
  have h := hp z hz
  rw [heq] at h
  dsimp only [P] at h
  rw [eval_shiftedSq d Q hDQ z hz] at h
  have hz0 : z ≠ 0 := by intro hz0; simp [hz0] at hz
  exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero _ hz0) h.symm)

theorem CircleTrigDegreeLE.sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℂ → ℝ)
    (hf : ∀ i ∈ s, CircleTrigDegreeLE d (f i)) :
    CircleTrigDegreeLE d (fun z => ∑ i ∈ s, f i z) := by
  classical
  have hExists (i : ι) (hi : i ∈ s) := hf i hi
  choose p hp using hExists
  let P : ι → ℂ[X] := fun i => if hi : i ∈ s then p i hi else 0
  refine ⟨∑ i ∈ s, P i, natDegree_sum_le_of_forall_le s P (fun i hi => ?_), fun z hz => ?_⟩
  · simpa only [P, dite_eq_left hi] using (hp i hi).1
  · rw [eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [P, dite_eq_left hi] using (hp i hi).2 z hz

end C174CircleFactor

end

end
