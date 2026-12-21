/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Basis.Degrees
import LeanPool.KPZDirectedLandscape.TASEP.Virtual.RowOperations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Probability.ConditionalProbability

/-! The virtual rows span all polynomial functions of the allowed degree at each level. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem virtual_rising_decompose {N : ℕ} (n : Fin N) (d : ℕ) (hd : d ≤ n.val)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    ∃ c : Fin N → ℝ, p = ∑ i : Fin N, C (c i) *
      (if i ≤ n then virtualRisingPolynomial (n.val - i.val) else 0) := by
  induction d generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    refine ⟨fun i => if i = n then p.coeff 0 else 0, ?_⟩
    rw [Finset.sum_eq_single n]
    · simpa [virtualRisingPolynomial] using he
    · intro i _ hi
      simp only [ite_eq_right hi, C_0, zero_mul]
    · simp
  | succ d ih =>
    let j : Fin N := ⟨n.val - (d + 1), by have := n.isLt; omega⟩
    have hj : j ≤ n := show n.val - (d + 1) ≤ n.val by omega
    have hjd : n.val - j.val = d + 1 := by dsimp [j]; omega
    let q := virtualRisingPolynomial (d + 1)
    have hqd : q.natDegree = d + 1 := virtual_rising_polynomial_natDegree _
    have hq : q.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (virtual_rising_polynomial_ne_zero _)
    let b := p.coeff (d + 1) / q.leadingCoeff
    let r := p - C b * q
    have hrle : r.natDegree ≤ d + 1 := (natDegree_sub_le _ _).trans
      (max_le hp ((natDegree_C_mul_le _ _).trans hqd.le))
    have hrcoeff : r.coeff (d + 1) = 0 := by
      rw [show r = p - C b * q from rfl, coeff_sub, coeff_C_mul, ← hqd, coeff_natDegree, hqd]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hq).symm
    have hr : r.natDegree ≤ d := by
      by_contra hn
      have he : r.natDegree = d + 1 := by omega
      rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hrcoeff
      rw [hrcoeff, natDegree_zero] at hn
      omega
    obtain ⟨c, hc⟩ := ih (by omega) r hr
    refine ⟨fun i => c i + if i = j then b else 0, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [← hc, Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, ite_eq_left hj, hjd, show virtualRisingPolynomial (d + 1) = q from rfl]
      exact (sub_add_cancel p _).symm
    · intro i _ hi
      simp only [ite_eq_right hi, C_0, zero_mul]
    · simp

open Classical in
theorem virtual_basis_eval_span {N : ℕ} (n : Fin N) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ n.val) :
    ∃ c : Fin N → ℝ, ∀ z : ℤ,
      p.eval (z : ℝ) = ∑ i : Fin N, c i * virtualPolynomial i n z := by
  obtain ⟨c, hc⟩ := virtual_rising_decompose n n.val le_rfl p hp
  refine ⟨c, fun z => ?_⟩
  rw [hc, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, eval_mul, eval_C, virtual_polynomial_eq_rising_eval i n hi]
  · rw [ite_eq_right hi, mul_zero, eval_zero, virtual_polynomial_before_birth (lt_of_not_ge hi),
      mul_zero]

end KPZDirectedLandscape.TASEP
