/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartInterpolation

/-!
# Extending real polynomial bounds from a short window

Lagrange interpolation controls both bounded enlargements and the
physical coefficients. The latter bound keeps the dependence on the
center explicit.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {N : ℕ} {p : ℝ[X]} {K c r t Z : ℝ}

/-- Cost of estimating a polynomial from its rows on a single window. -/
def windowCost (N : ℕ) : ℝ := 1 + ∑ i ∈ range (N + 1), rowWeight N i

theorem windowCost_pos (N : ℕ) : 0 < windowCost N := by
  have h : 0 ≤ ∑ i ∈ range (N + 1), rowWeight N i := sum_nonneg fun i _ => rowWeight_nonneg N i
  unfold windowCost
  linarith

theorem rowWeight_le {i : ℕ} (hi : i ≤ N) : rowWeight N i ≤ windowCost N := by
  have hh := single_le_sum (f := rowWeight N) (fun i _ => rowWeight_nonneg N i)
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  unfold windowCost
  linarith

theorem eval_integer_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K)
    (hv : ∀ i ∈ range (N + 1), |p.eval (i : ℝ)| ≤ K) (ht : |t| ≤ Z) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * Z ^ N := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (N + 1), rowWeight N i * K * Z ^ N := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul (interpolate_coeff hp hv i)
        ((pow_le_pow_left₀ (abs_nonneg _) ht i).trans
          (pow_le_pow_right₀ hZ (Nat.le_of_lt_succ (mem_range.mp hi)))) (by positivity)
        (mul_nonneg (rowWeight_nonneg _ _) hK)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK)
        (pow_nonneg (zero_le_one.trans hZ) _)
      unfold windowCost
      linarith

/-- A polynomial bounded on a short window stays polynomially bounded
on an enlarged window. The center and radius are arbitrary. -/
theorem window_extension (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 0 < r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (ht : |t - c| ≤ Z * r) (hZ : 1 ≤ Z) :
    |p.eval t| ≤ windowCost N * K * (((N : ℝ) + 1) * Z) ^ N := by
  let a := (N : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ha' : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) N]
  let q := p.comp (C c + C (r / a) * X)
  have hq : q.natDegree ≤ N := by
    have h₁ : (C c + C (r / a) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hp h₁).trans ?_)
    simp
  have hu : ∀ i ∈ range (N + 1), |q.eval (i : ℝ)| ≤ K := by
    intro i hi
    unfold q
    rw [eval_comp]
    refine hv _ ?_
    simp only [eval_add, eval_C, eval_mul, eval_X, add_sub_cancel_left]
    have hi' : (i : ℝ) ≤ a := by unfold a; exact_mod_cast (mem_range.mp hi).le
    rw [abs_of_nonneg (by positivity : 0 ≤ r / a * i), div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hi' hr.le
  let u := a * ((t - c) / r)
  have ht' : |u| ≤ a * Z := by
    rw [show |u| = _ from abs_mul a ((t - c) / r), abs_of_pos ha, abs_div, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr ht) ha.le
  have ht'' : q.eval u = p.eval t := by
    simp only [q, eval_comp, eval_add, eval_C, eval_mul, eval_X]
    congr 1
    unfold u
    field_simp
    ring
  rw [← ht'']
  exact eval_integer_extension hq hK hu ht' (one_le_mul_of_one_le_of_one_le ha' hZ)

/-- Cost of extrapolation to a point at normalized distance at most `Z`. -/
def remoteCost (N : ℕ) (Z K : ℝ) :=
  windowCost N * (windowCost N * K * (((N : ℝ) + 1) * Z) ^ N)

/-- Every coefficient in physical coordinates is controlled by the
polynomial bound on a window of radius at least one. -/
theorem window_coeff (hp : p.natDegree ≤ N) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hv : ∀ s : ℝ, |s - c| ≤ r → |p.eval s| ≤ K)
    (hc : (N : ℝ) + |c| ≤ Z) (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ N) :
    |p.coeff i| ≤ remoteCost N Z K := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hw := windowCost_pos N
  refine (interpolate_coeff hp (F := windowCost N * K * (((N : ℝ) + 1) * Z) ^ N) ?_ i).trans ?_
  · intro j hj
    refine window_extension hp hK (zero_lt_one.trans_le hr) hv ?_ hZ
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    exact (abs_sub _ _).trans <| (add_le_add
      (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] using hj' : |(j : ℝ)| ≤
        N) le_rfl).trans <|
      hc.trans (le_mul_of_one_le_right hz hr)
  · exact mul_le_mul_of_nonneg_right (rowWeight_le hi) (by positivity)

end Chowla.PrimeTwist.Spectrum
