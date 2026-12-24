/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Series
public import LeanPool.OrdinaryChowla.Bipartition.Normal

/-!
# Eliminating excess rational coefficients

If the coefficients above a target degree are integral, a bound on
a sufficiently long interval prevents any such coefficient from
being the leading term.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Polynomial

variable {d N : ℕ} {h c K : ℝ}

theorem trim_degree {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z)
    (hv : ∀ t : ℝ, |t - c| ≤ h → |p.eval t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    p.natDegree ≤ d := by
  by_contra! hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hne
  have hh := (le_max_left _ _).trans_lt hr
  have hh₀ := zero_lt_one.trans hh
  obtain ⟨z, hz⟩ := hc p.natDegree hne hd
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact (leadingCoeff_ne_zero.mpr hp) hz
  have hz₁ : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz' : (1 : ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz₀)
    exact_mod_cast hz'
  have hu := Poly.translated_bound hd hh₀ hv hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree, hz] at hu
  apply ((le_max_right _ _).trans_lt hr).not_ge
  have hn : 1 ≤ p.natDegree := by omega
  exact (show h ≤ h ^ p.natDegree by
      simpa only [pow_one] using pow_le_pow_right₀ hh.le hn).trans
    ((le_mul_of_one_le_left (by positivity) hz₁).trans hu)

/-- The same integral approximant truncated at degree d still works,
without change in the accuracy. -/
theorem trim_approximant {v : ℕ → ℝ} {D : ℕ → ℤ} (hd : d ≤ N)
    (hv : ∀ t : ℝ, |t - c| ≤ h → |coeffEval d v t - rightEval N D t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    ∀ t : ℝ, |t - c| ≤ h → |coeffEval d v t - rightEval d D t| ≤ K := by
  let p := Poly.series d v - Poly.series N (fun j => (D j : ℝ))
  have hp : p.natDegree ≤ N := (natDegree_sub_le _ _).trans
    (max_le ((Poly.series_degree _ _).trans hd) (Poly.series_degree _ _))
  have hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z := by
    intro i hi hi'
    refine ⟨-D i, ?_⟩
    rw [show p = _ from rfl, coeff_sub, Poly.series_coeff_all, ite_eq_right (not_le.mpr hi),
      Poly.series_coeff hi', zero_sub, Int.cast_neg]
  have he : ∀ t : ℝ, |t - c| ≤ h → |p.eval t| ≤ K := by
    simpa only [p, eval_sub, Poly.series_eval, rightEval] using hv
  have hh := trim_degree hp hc he hr
  have ht (t : ℝ) : p.eval t = coeffEval d v t - rightEval d D t := by
    rw [← Poly.eval_of_coeff hh]
    unfold rightEval coeffEval
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show p = _ from rfl, coeff_sub, Poly.series_coeff hi', Poly.series_coeff (hi'.trans hd),
        sub_mul]
  intro t htc
  rw [← ht]
  exact he t htc

variable {α : Type*} [Fintype α] {m : α → ℤ} {v : ℕ → α → ℝ}
  {R : ℕ → α → ℤ} {b : ℕ} {A : ℕ → ℤ}

theorem weighted_eval (d : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ) (t : ℝ) :
    coeffEval d (fun j => ∑ i, (m i : ℝ) * v j i) t =
      ∑ i, (m i : ℝ) * vectorEval d v t i := by
  simp only [coeffEval, vectorEval, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem weighted_normal (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (t : ℝ) :
    (∑ i, (m i : ℝ) * vectorEval (2 * d) (Poly.normalVector d b v R) t i) =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b : ℝ) * v j i - R j i)) t := by
  rw [weighted_eval d m (fun j i => (b : ℝ) * v j i - R j i)]
  exact sum_congr rfl fun i _ => by
    simp only [vectorEval, Poly.normalVector, Poly.eval_pad]

theorem weighted_transfer (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (A : ℕ → ℤ) (t : ℝ) :
    (b : ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) -
      rightEval d (fun j => ∑ i, m i * R j i) t - rightEval d A t =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b : ℝ) * v j i - R j i)) t - rightEval d A t := by
  rw [← weighted_eval, ← Poly.eval_scale]
  unfold rightEval
  rw [← Poly.eval_sub]
  congr 2
  funext j
  rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

/-- Undo the dilation and the right horizontal translation, without
enlarging either the accuracy or the degree of the original orbit. -/
theorem undo_normal
    (hv : ∀ t : ℝ, |t - c| ≤ h →
      |(∑ i, (m i : ℝ) * vectorEval (2 * d) (Poly.normalVector d b v R) t i) -
        rightEval (2 * d) A t| ≤ K)
    (hr : max 1 (Poly.interpolation (2 * d) * K) < h) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t - c| ≤ h →
      |(b : ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) - rightEval d D t| ≤ K := by
  simp only [weighted_normal] at hv
  have he := trim_approximant (d := d) (by omega) hv hr
  refine ⟨fun j => (∑ i, m i * R j i) + A j, fun t ht => ?_⟩
  have hsum : rightEval d (fun j => (∑ i, m i * R j i) + A j) t =
      rightEval d (fun j => ∑ i, m i * R j i) t + rightEval d A t := by
    simp only [rightEval, coeffEval, Int.cast_add, add_mul, sum_add_distrib]
  rw [hsum, ← sub_sub, weighted_transfer d b m v R A t]
  exact he t ht

end Chowla.PrimeTwist.Spectrum
