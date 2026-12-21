/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Series
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Coefficients
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Charge
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Applying cycle-count bounds to an immanant

Two ways of estimating the series give the same conclusion. At the
smaller orders one can test a polynomial against the whole envelope. For
larger orders one can pay separately for the largest charged coefficient
in each group.
-/

public section

namespace LiebAll.Cycles

open Finset Lieb Real

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {H x M : ℝ} {R : ℕ → ℝ}

/-- Apply a verified schedule to the positive-degree coefficients. -/
theorem series_le_of_verify {S : ℕ} {p : List ℕ} {m u : ℕ} {bs : List (Line × ℕ)}
    (h : verify S p m u bs = true) (hS : 0 < S)
    (c : ℕ → ℝ) (hx : 0 ≤ x)
    (hc : ∀ j < p.length, c (j + 1) ≤ (p[j]?.getD 0 : ℕ) / (S : ℝ)) :
    1 + (∑ j ∈ range p.length, c (j+1) * x^(j+1) / (j+1).factorial) ≤
      exp (envelope m x) := by
  let v (i : ℕ) := if i = 0 then (1:ℝ) else c i
  have hS' : (0:ℝ) < S := Nat.cast_pos.mpr hS
  have hv (i : ℕ) (hi : i < (S::p).length) :
      v i ≤ ((S::p)[i]?.getD 0 : ℕ) / (S : ℝ) := by
    cases i with
    | zero =>
      simp only [v, ite_true, List.getElem?_cons_zero, Option.getD_some, div_self hS'.ne', le_refl]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simpa only [v, Nat.succ_ne_zero, ite_false, List.getElem?_cons_succ] using hc i hi
  have he := sum_le_egf (S::p) v hx hv
  rw [List.length_cons, sum_range_succ', add_comm] at he
  simp only [v, ite_true, Nat.succ_ne_zero, ite_false, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one] at he
  apply he.trans
  rw [div_le_iff₀ hS', mul_comm]
  exact verify_sound h hx

/-- Normalized immanant estimate using all polynomial coefficients.
Here `m` is the upper endpoint of the order band used in the permanent
estimates. -/
theorem immanant_le_of_verify (p : Nat.Partition n) (hdiag : ∀ i, A i i = 1)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (h : SignedHypothesis A H x M R)
    {S : ℕ} {q : List ℕ} {m u : ℕ} {bs : List (Line × ℕ)}
    (htest : verify S q m u bs = true) (hS : 0 < S) (hlen : q.length = n / 2)
    (hc : ∀ j < n / 2, seriesCoeff p M R (j + 1) ≤ (q[j]?.getD 0 : ℕ) / (S : ℝ)) :
    (normImmanant p A).re ≤ exp (H + envelope m x) := by
  rw [exp_add, ← inv_mul_le_iff₀ (exp_pos H), ← exp_neg]
  apply (immanant_le_series p hdiag hH h).trans
  rw [← hlen] at hc ⊢
  exact series_le_of_verify htest hS _ hx hc

/-- The order-144 square target in the same notation as the normalized
immanant series. -/
theorem Square.immanant_le (p : Nat.Partition 144)
    {A : Matrix (Fin 144) (Fin 144) ℂ} (hdiag : ∀ i, A i i = 1)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (h : SignedHypothesis A H x M R)
    (hc : ∀ j < 72, seriesCoeff p M R (j + 1) ≤
      (Square.positiveCoeffs[j]?.getD 0 : ℕ) / (Square.unitScale : ℝ)) :
    (normImmanant p A).re ≤ exp (H + envelope 144 x) := by
  exact immanant_le_of_verify p hdiag hH hx h Square.verified (by decide +kernel)
    (by decide +kernel) hc

/-- Apply a separate maximum for each of the four slope groups at orders
where the improved crossover estimate is available. -/
theorem immanant_le_of_charges (p : Nat.Partition n) (hdiag : ∀ i, A i i = 1)
    (hH : 0 ≤ H) (hx : 0 ≤ x) (h : SignedHypothesis A H x M R)
    (w : Line → ℝ) {m : ℕ} (hm : 220 ≤ m) (hw : ∀ l, 0 ≤ w l)
    (hbudget : ∑ l ∈ Line.all, w l ≤ 1)
    (hc : ∀ j < n / 2, ∃ l : Line,
      seriesCoeff p M R (j + 1) * exp (l.cost * (m : ℝ) / denominator) * l.penalty ≤
        w l * (l.slope / (denominator : ℝ)) ^ (j + 1)) :
    (normImmanant p A).re ≤ exp (H + envelope m x) := by
  rw [exp_add, ← inv_mul_le_iff₀ (exp_pos H), ← exp_neg]
  exact (immanant_le_series p hdiag hH h).trans (sum_le_envelope _ _ w hm hx hw hbudget hc)

/-- Combine the four permanent estimates at order `n` with any of the
immanant comparisons for an order band ending at `m`. -/
theorem comparison_of_four_bounds (p : Nat.Partition n) {m : ℕ} (hm : n ≤ m)
    (him : (normImmanant p A).re ≤ exp (H + envelope m x))
    (h₀ : exp (H + 279849 / 5000000 * x) ≤ A.permanent.re)
    (h₁ : exp (H + (1 / 10 * x - 17 / 1000 * n)) ≤ A.permanent.re)
    (h₂ : exp (H + (3 / 25 * x - 1 / 40 * n)) ≤ A.permanent.re)
    (h₃ : exp (H + (7 / 50 * x - 13 / 250 * n)) ≤ A.permanent.re) :
    (normImmanant p A).re ≤ A.permanent.re := by
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  apply him.trans
  simp only [envelope, add_max, exp_monotone.map_max, max_le_iff]
  refine ⟨⟨h₀,le_trans ?_ h₁⟩,le_trans ?_ h₂,le_trans ?_ h₃⟩
  all_goals gcongr

end LiebAll.Cycles
