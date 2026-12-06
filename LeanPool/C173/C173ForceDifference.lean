/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ScalarExtractor
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Difference estimates for the force and polynomial observables in C173. -/

@[expose] public section

namespace C173

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The literal vector force in Eq. (1), before the negative sign in the drift. -/
noncomputable def quarticForce (K : ι → ι → ℝ) (g h x : ι → ℝ) : ι → ℝ :=
  fun i ↦ (∑ j, K i j * x j) + g i * x i ^ 3 + h i

/-- The pointwise force equals evaluation of the accepted polynomial force coordinates. -/
theorem quarticForce_eq_eval (K : ι → ι → ℝ) (g h x : ι → ℝ) (i : ι) :
    quarticForce K g h x i = eval x (ScalarExtractor.force K g h i) := by
  simp only [quarticForce, ScalarExtractor.force, ScalarExtractor.coupling, map_add, map_sum,
    map_mul, map_pow, eval_C, eval_X]

private theorem abs_apply_le_sup (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

private theorem abs_sub_apply_le_sup (x y : ι → ℝ) (i : ι) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Pi.sub_apply] using abs_apply_le_sup (x - y) i

omit [Fintype ι] in
private theorem abs_cube_sub_le (u v : ℝ) :
    |u ^ 3 - v ^ 3| ≤ 2 * (u ^ 2 + v ^ 2) * |u - v| := by
  have hsquare : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v, sq_nonneg u, sq_nonneg v]
  have hquad : |u ^ 2 + u * v + v ^ 2| ≤ 2 * (u ^ 2 + v ^ 2) := by
    calc
      _ ≤ |u ^ 2 + u * v| + |v ^ 2| := abs_add_le _ _
      _ ≤ (|u ^ 2| + |u * v|) + |v ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg (sq_nonneg v)]
        linarith
  rw [show u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hquad (abs_nonneg _)

/-- The force has a uniform quadratic growth factor in its sup-norm difference.
The bound holds for any real couplings, quartic strengths, and constant fields. -/
theorem quarticForce_sub_bound (K : ι → ι → ℝ) (g h : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ι → ℝ,
      ‖quarticForce K g h x - quarticForce K g h y‖ ≤
        C * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖x - y‖ := by
  let A : ℝ := ∑ i, ∑ j, |K i j|
  let B : ℝ := ∑ i, |g i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨A + 2 * B, by positivity, ?_⟩
  intro x y
  have hx (i : ι) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_sup x i) 2
  have hy (i : ι) : y i ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_sup y i) 2
  have hcoordLinear (i : ι) : |∑ j, K i j * (x j - y j)| ≤ A * ‖x - y‖ := by
    calc
      _ ≤ ∑ j, |K i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |K i j| * ‖x - y‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub_apply_le_sup x y j) (abs_nonneg _)
      _ = (∑ j, |K i j|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun k ↦ ∑ j, |K k j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hcoordCube (i : ι) : |g i * (x i ^ 3 - y i ^ 3)| ≤
      2 * B * (‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖x - y‖ := by
    have hgi : |g i| ≤ B := Finset.single_le_sum (f := fun j ↦ |g j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have htwo : 0 ≤ (2 : ℝ) := by norm_num
    have hS (i : ι) : 0 ≤ 2 * (x i ^ 2 + y i ^ 2) := by positivity
    calc
      _ ≤ |g i| * (2 * (x i ^ 2 + y i ^ 2) * |x i - y i|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_cube_sub_le _ _) (abs_nonneg _)
      _ ≤ B * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖x - y‖) := by
        refine mul_le_mul hgi ?_ (mul_nonneg (hS i) (abs_nonneg _)) hB
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hx i) (hy i)) htwo)
          (abs_sub_apply_le_sup x y i) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hX : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by positivity
  have hfac : A + (2 * B) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
      (A + 2 * B) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hA (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hbound0 : 0 ≤ (A + 2 * B) * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖x - y‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg hbound0).2
  intro i
  have hdiff : (quarticForce K g h x - quarticForce K g h y) i =
      (∑ j, K i j * (x j - y j)) + g i * (x i ^ 3 - y i ^ 3) := by
    simp only [quarticForce, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [Real.norm_eq_abs, hdiff]
  calc
    _ ≤ |∑ j, K i j * (x j - y j)| + |g i * (x i ^ 3 - y i ^ 3)| := abs_add_le _ _
    _ ≤ A * ‖x - y‖ + 2 * B * (‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖x - y‖ :=
      add_le_add (hcoordLinear i) (hcoordCube i)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)

private theorem polynomial_eval_value_and_sub_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (x y : ι → ℝ) (R : ℝ),
      1 ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |eval x p| ≤ C * R ^ k ∧ |eval x p - eval y p| ≤ C * R ^ k * ‖x - y‖ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|, abs_nonneg _, 0, ?_⟩
    intro x y R _ _ _
    simp only [eval_C, pow_zero, mul_one, sub_self, abs_zero, le_refl, true_and]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  | add p q hp hq =>
    obtain ⟨C, hC, m, hp⟩ := hp
    obtain ⟨D, hD, n, hq⟩ := hq
    refine ⟨C + D, add_nonneg hC hD, max m n, ?_⟩
    intro x y R hR hx hy
    obtain ⟨hpv, hpd⟩ := hp x y R hR hx hy
    obtain ⟨hqv, hqd⟩ := hq x y R hR hx hy
    have hm : C * R ^ m ≤ C * R ^ max m n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC
    have hn : D * R ^ n ≤ D * R ^ max m n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) hD
    simp only [map_add, add_mul]
    constructor
    · exact (abs_add_le _ _).trans (add_le_add (hpv.trans hm) (hqv.trans hn))
    · rw [show eval x p + eval x q - (eval y p + eval y q) =
          (eval x p - eval y p) + (eval x q - eval y q) by ring]
      exact (abs_add_le _ _).trans (add_le_add
        (hpd.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
        (hqd.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))
  | mul_X p i hp =>
    obtain ⟨C, hC, k, hp⟩ := hp
    refine ⟨2 * C, by positivity, k + 1, ?_⟩
    intro x y R hR hx hy
    obtain ⟨hpv, hpd⟩ := hp x y R hR hx hy
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have hcoords (z : ι → ℝ) (hz : ‖z‖ ≤ R) : |z i| ≤ R :=
      (abs_apply_le_sup z i).trans hz
    have hCR : 0 ≤ C * R ^ k := by positivity
    simp only [map_mul, eval_X]
    constructor
    · rw [abs_mul]
      calc
        _ ≤ C * R ^ k * R := mul_le_mul hpv (hcoords x hx) (abs_nonneg _) hCR
        _ = C * R ^ (k + 1) := by rw [pow_succ, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [show eval x p * x i - eval y p * y i =
          eval x p * (x i - y i) + (eval x p - eval y p) * y i by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (C * R ^ k * ‖x - y‖) + (C * R ^ k * ‖x - y‖) * R := by
          exact add_le_add (mul_le_mul hpv (abs_sub_apply_le_sup x y i) (abs_nonneg _) hCR)
            (mul_le_mul hpd (hcoords y hy) (abs_nonneg _) (mul_nonneg hCR (norm_nonneg _)))
        _ ≤ (C * R ^ k * ‖x - y‖) * R + (C * R ^ k * ‖x - y‖) * R :=
          add_le_add (le_mul_of_one_le_right (by positivity) hR) le_rfl
        _ = _ := by rw [pow_succ]; ring

/-- A real polynomial changes by at most a polynomial growth factor times the
sup-norm separation of the two states. -/
theorem polynomial_eval_sub_bound (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x y : ι → ℝ,
      |eval x p - eval y p| ≤ C * (1 + ‖x‖ + ‖y‖) ^ k * ‖x - y‖ := by
  obtain ⟨C, hC, k, hp⟩ := polynomial_eval_value_and_sub_bound p
  refine ⟨C, hC, k, ?_⟩
  intro x y
  exact (hp x y (1 + ‖x‖ + ‖y‖) (by linarith [norm_nonneg x, norm_nonneg y])
    (by linarith [norm_nonneg y]) (by linarith [norm_nonneg x])).2

end C173
