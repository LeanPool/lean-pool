/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.AuxiliaryPolynomial
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar

/-! # Uniform bounds for sums of monomials on a polydisc -/

public section
namespace ExponentialGraph
open MvPolynomial Finset

private theorem norm_pow_sub_le (z w : ℂ) (U : ℝ) (hU : 1 ≤ U)
    (hz : ‖z‖ ≤ U) (hw : ‖w‖ ≤ U) (a : ℕ) :
    ‖z ^ a - w ^ a‖ ≤ (a : ℝ) * U ^ a * ‖z - w‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hzp : ‖z ^ a‖ ≤ U ^ a := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _
    have hp : U ^ a ≤ U ^ (a + 1) := pow_le_pow_right₀ hU (by omega)
    rw [pow_succ z, pow_succ w, show z ^ a * z - w ^ a * w =
      z ^ a * (z - w) + (z ^ a - w ^ a) * w by ring]
    calc
      _ ≤ ‖z ^ a * (z - w)‖ + ‖(z ^ a - w ^ a) * w‖ := norm_add_le _ _
      _ ≤ U ^ (a + 1) * ‖z - w‖ + ((a : ℝ) * U ^ a * ‖z - w‖) * U := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hzp.trans hp) (norm_nonneg _))
          (mul_le_mul ih hw (norm_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ U, Nat.cast_succ]; ring

private theorem norm_prod_sub_le {J : Type*} (s : Finset J) (z w : J → ℂ) (V L : ℝ)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hz : ∀ j, ‖z j‖ ≤ V) (hw : ∀ j, ‖w j‖ ≤ V)
    (hd : ∀ j, ‖z j - w j‖ ≤ L * V) :
    ‖(∏ j ∈ s, z j) - ∏ j ∈ s, w j‖ ≤ (s.card : ℝ) * L * V ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hzp : ‖∏ i ∈ s, z i‖ ≤ V ^ s.card := by
      calc
        _ ≤ ∏ i ∈ s, ‖z i‖ := Finset.norm_prod_le ..
        _ ≤ ∏ _i ∈ s, V := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hz i)
        _ = _ := Finset.prod_const _
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      show z j * (∏ i ∈ s, z i) - w j * (∏ i ∈ s, w i) =
        (z j - w j) * (∏ i ∈ s, z i) + w j * ((∏ i ∈ s, z i) - ∏ i ∈ s, w i) by ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (L * V) * V ^ s.card + V * ((s.card : ℝ) * L * V ^ s.card) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hd j) hzp (norm_nonneg _) (by positivity))
          (mul_le_mul (hw j) ih (norm_nonneg _) hV)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

/-- Sum of monomials with an explicit coefficient and exponent presentation. -/
@[expose] noncomputable def monomialSum {I J : Type*} [Fintype J] (e : J → I →₀ ℕ)
    (c : J → ℂ) : MvPolynomial I ℂ := ∑ j, monomial (e j) (c j)

/-- Evaluation is bounded by the coefficient one-norm of the presentation. -/
theorem norm_monomialSum_le {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I →₀ ℕ) (c : J → ℂ) (a : ℕ) (he : ∀ j i, e j i ≤ a)
    (U : ℝ) (hU : 1 ≤ U) (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ U) :
    ‖(monomialSum e c).eval z‖ ≤ (∑ j, ‖c j‖) * U ^ (a * Fintype.card I) := by
  simp only [monomialSum, eval_sum, eval_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  calc
    _ ≤ ∑ j, ‖c j * ∏ i, z i ^ e j i‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * U ^ (a * Fintype.card I) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, pow_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ ∏ i, ‖z i ^ e j i‖ := Finset.norm_prod_le ..
        _ ≤ ∏ _i : I, U ^ a := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hz i) _).trans (pow_le_pow_right₀ hU (he j i)))
        _ = _ := by simp
    _ = _ := (Finset.sum_mul ..).symm

/-- Difference bound for the same presentation at two points of the polydisc. -/
theorem norm_monomialSum_sub_le {I J : Type*} [Fintype I] [Fintype J]
    (e : J → I →₀ ℕ) (c : J → ℂ) (a : ℕ) (he : ∀ j i, e j i ≤ a)
    (U : ℝ) (hU : 1 ≤ U) (z w : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ U) (hw : ∀ i, ‖w i‖ ≤ U)
    (δ : ℝ) (hδ : 0 ≤ δ) (hd : ∀ i, ‖z i - w i‖ ≤ δ) :
    ‖(monomialSum e c).eval z - (monomialSum e c).eval w‖ ≤
      (∑ j, ‖c j‖) * ((a * Fintype.card I : ℕ) : ℝ) * U ^ (a * Fintype.card I) * δ := by
  simp only [monomialSum, eval_sum, eval_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖c j * (∏ i, z i ^ e j i) - c j * (∏ i, w i ^ e j i)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * ((Fintype.card I : ℝ) * ((a : ℝ) * δ) * U ^ (a * Fintype.card I)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, norm_mul, pow_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hb (v : I → ℂ) (hv : ∀ i, ‖v i‖ ≤ U) (i : I) : ‖v i ^ e j i‖ ≤ U ^ a := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans (pow_le_pow_right₀ hU (he j i))
      have hh (i : I) : ‖z i ^ e j i - w i ^ e j i‖ ≤ ((a : ℝ) * δ) * U ^ a := by
        refine (norm_pow_sub_le (z i) (w i) U hU (hz i) (hw i) _).trans ?_
        have hi : (e j i : ℝ) ≤ a := by exact_mod_cast he j i
        calc
          _ ≤ (a : ℝ) * U ^ a * δ := mul_le_mul
            (mul_le_mul hi (pow_le_pow_right₀ hU (he j i)) (by positivity) (by positivity))
              (hd i) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      simpa only [Finset.card_univ] using norm_prod_sub_le Finset.univ
        (fun i ↦ z i ^ e j i) (fun i ↦ w i ^ e j i) (U ^ a) ((a : ℝ) * δ)
        (by positivity) (by positivity) (hb z hz) (hb w hw) hh
    _ = _ := by rw [← Finset.sum_mul, Nat.cast_mul]; ring

end ExponentialGraph
