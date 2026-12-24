/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Labels
public import LeanPool.OrdinaryChowla.PrimeTwist.QuadraticGrid

/-!
# Pointwise majorization of the prescribed prime edges

For each pair of positions the grid kernel counts every retained prime
pair with positive weight. Splitting off the summable principal tail
leaves a nonnegative spectral weight controlled by the prime error.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {P : Finset ℕ} {m : ℕ} {Y Q : ℝ}

/-- Spectral weight of the entire prime band. -/
def primeWeight (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  ‖primeSum P (1 : DirichletCharacter ℂ 1) (time z)‖ ^ 2

/-- Residual weight after removal of the summable part. -/
def residual (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  max (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0

theorem residual_nonneg (P : Finset ℕ) (z : ℕ × ℕ) : 0 ≤ residual P z := le_max_right _ _

theorem residual_le {E : ℝ} (h : PrimeBound 1 m P E) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    residual P z ≤ 2 * E ^ 2 := by
  have hb := h.squared (1 : DirichletCharacter ℂ 1) 1 hz
  simp only [one_pow, inv_one, principalCoeff, ite_true] at hb
  exact max_le (sub_le_iff_le_add.mpr hb) (by positivity)

theorem weight_split (P : Finset ℕ) (z : ℕ × ℕ) {r : ℝ} (hr : r ≤ 1) :
    primeWeight P z * r ≤ residual P z * r + 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z) := by
  have hw : 0 ≤ primeWeight P z := sq_nonneg _
  have hdiff : 0 ≤ primeWeight P z - residual P z := by
    exact sub_nonneg.mpr (max_le (sub_le_self _ (mul_nonneg (by positivity)
      (tailWeight_nonneg _))) hw)
  have ht := le_max_left (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0
  change _ ≤ residual P z at ht
  nlinarith [mul_le_of_le_one_right hdiff hr]

theorem shifted_prime_series (hP : ∀ p ∈ P, p ≠ 0) (a t : ℝ) :
    series P (fun _ => 1) (fun p => a + Real.log p) t =
      osc t a * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, primeSum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hu : IsUnit (p : ZMod 1) := by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one
  rw [one_mul, osc_add, osc_log_nat t (hP p hp), MulChar.one_apply hu, one_mul]

theorem prime_grid_identity (hP : ∀ p ∈ P, p ≠ 0) (m : ℕ) (a c : ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, fejer m (a + Real.log p - (c + Real.log q))) =
      ∑ z ∈ grid m, primeWeight P z * (osc (time z) (a - c)).re := by
  have h := congrArg Complex.re (grid_series m P P (fun _ => 1) (fun _ => 1)
    (fun p => a + Real.log p) (fun q => c + Real.log q))
  simp only [Complex.re_sum, map_one, one_mul, ofReal_re] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [shifted_prime_series hP, shifted_prime_series hP, map_mul, mul_mul_mul_comm,
    ← osc_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, primeWeight, mul_comm]

theorem prime_edge_majorant {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p, q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ∑ z ∈ grid m, primeWeight (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re := by
  have hp₀ : ∀ p ∈ dyadicPrimes Q, p ≠ 0 := fun p hp => (mem_dyadicPrimes.mp hp).2.2.ne_zero
  have hsub : E ⊆ dyadicPrimes Q ×ˢ dyadicPrimes Q := fun _ he =>
    mem_product.mpr ⟨(hE he).1, (hE he).2.1⟩
  rw [← prime_grid_identity hp₀, ← nsmul_eq_mul, ← sum_const]
  let F := fun pq : ℕ × ℕ =>
    fejer m (Real.log x + Real.log pq.1 - (Real.log y + Real.log pq.2))
  calc
    _ ≤ 4 * ∑ pq ∈ E, F pq := by
      rw [mul_sum]
      refine sum_le_sum fun pq hpq => ?_
      obtain ⟨hp, hq, hloc⟩ := hE hpq
      exact kernel_large_on_edge hQ hY (ε := 1) (by simpa using hm) hx hy
        (mem_dyadicPrimes.mp hp).1 (mem_dyadicPrimes.mp hq).1 (by simpa using hloc)
    _ ≤ 4 * ∑ pq ∈ dyadicPrimes Q ×ˢ dyadicPrimes Q, F pq :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fejer_nonneg _ _)) (by norm_num)
    _ = _ := by rw [sum_product]

theorem prime_edge_split {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p, q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ((∑ z ∈ grid m, residual (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re) +
        18432 * ((dyadicPrimes Q).card : ℝ) ^ 2 * (131072 * (m : ℝ))) := by
  refine (prime_edge_majorant hQ hY hm hx hy E hE).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hbound : ∀ z, (osc (time z) (Real.log x - Real.log y)).re ≤ 1 :=
    fun z => (Complex.re_le_norm _).trans (norm_osc _ _).le
  refine (sum_le_sum (fun z _ => weight_split (dyadicPrimes Q) z (hbound z))).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity))

end Chowla.PrimeTwist.Spectrum
