/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Volume

/-!
# Reducing the covariance estimate to one scalar inequality per row
-/

public section

namespace Lieb.Frame
open Matrix Finset Phase
open scoped ComplexOrder
variable {n : ℕ} {V X : Mat n} {M r s t β δ : ℝ} {q : Fin n → ℝ}

/-- The row test uses only the response curve and the two bounds on m.
The thinning probability can be chosen separately in each row. -/
@[expose] def RowTest (M r s t β δ : ℝ) : Prop :=
  ∀ x q m : ℝ, 0 ≤ x → 0 < q → q ≤ 1 → q ≤ m → m ≤ M →
    ((q = 1 ∧ x ≤ r) ∨ x*q = s - (s-r)*q) →
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      4*x*q/M + t*q * (1 - averageResolvent (t*m)) + β * ratio q ^ 2 * (q*(m-q)) ≤
        Real.log (retention q) + gain p (1 + 4*x + t*m) + δ

theorem load_smul (A : Mat n) (t : ℝ) (q : Fin n → ℝ) (i : Fin n) :
    load A (fun j => t*q j) i = t * load A q i := by
  simp only [load, mul_sum, mul_assoc]

theorem covariance_apply (hd : ∀ i, (V * Vᴴ) i i = 1) (hX : X.PosSemidef)
    (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ t) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    (∑ i, gain (p i) (1 + 4 * row V X i + t * load (V * Vᴴ) q i)) -
      4*X.trace.re - (∑ i, t*q i * (1 - averageResolvent (t * load (V * Vᴴ) q i))) ≤
      Real.log (V * Vᴴ).permanent.re := by
  have h := covariance_rows hd (fun i => mul_nonneg ht (hq i))
    (hX.smul (show (0 : ℝ) ≤ 4 by norm_num)) hp hu
  have hr (i : Fin n) : row V ((4:ℝ) • X) i = 4 * row V X i := by
    simp only [row, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.smul_re,
      smul_eq_mul]
  simp only [load_smul, hr, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h
  simp only [mul_sub, mul_one, sum_sub_distrib]
  linarith

theorem RowTest.lower (h : RowTest M r s t β δ) (ht : 0 ≤ t) (hb : 0 ≤ β)
    (hM : 0 < M) (hs : 0 < s) (hd : ∀ i, (V * Vᴴ) i i = 1)
    (hX : X.PosSemidef) (he : q = weights V X r s) (hc : Capped V q M)
    (htr : M * X.trace.re = ∑ i, q i * row V X i) :
    Real.exp (cost q + (β * frobSq (V * Vᴴ) q - δ*n)) ≤ (V * Vᴴ).permanent.re := by
  let A := V * Vᴴ
  have ha := isHermitian_mul_conjTranspose_self V
  have hq (i) : 0 < q i := by rw [he]; exact response_pos _ _ hs
  have hu (i) : q i ≤ 1 := by rw [he]; exact response_le _ _ hs
  have hm (i) := load_lower hd (fun j => (hq j).le) i
  have htest (i : Fin n) := h (row V X i) (q i) (load A q i) (row_nonneg V hX i)
    (hq i) (hu i) (hm i) (hc.load_le hd i) (by rw [he]; exact response_cases _ _ hs)
  choose p hp hp' hrow using htest
  have hsum := sum_le_sum (s := univ) (fun i _ => hrow i)
  have heq : ∑ i, 4 * row V X i * q i / M = 4 * X.trace.re := by
    rw [← sum_div, div_eq_iff hM.ne', show 4 * X.trace.re * M = 4 * (M * X.trace.re) by ring,
      htr, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have he' (i) : β * (ratio (q i))^2 * (q i * (load A q i - q i)) =
      β * (ratio (q i)^2 * rowSq A q i) := by rw [rowSq_eq ha hd, mul_assoc]
  simp only [sum_add_distrib, heq, he', sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum] at hsum
  have hw := covariance_apply hd hX (fun i => (hq i).le) ht hp hp'
  have hf := mul_le_mul_of_nonneg_left (frobSq_le_rows ha (fun i => (hq i).le)) hb
  rw [← Real.le_log_iff_exp_le (one_pos.trans_le (one_le_permanent_of_corr
    (posSemidef_self_mul_conjTranspose V) hd))]
  unfold cost
  dsimp [A] at hsum
  linarith

end Lieb.Frame
