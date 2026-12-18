/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Top two coefficients of translated charts

Values at consecutive integers suffice to recover the error in both
leading coefficients. The corresponding constants depend only on degree.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Polynomial

variable {d : ℕ} {p q : ℝ[X]} {F Δ s b : ℝ}

/-- Sum of absolute values of one row of the fixed interpolation matrix. -/
def rowWeight (d k : ℕ) : ℝ :=
  ∑ i ∈ range (d + 1), |(Lagrange.basis (range (d + 1))
    (fun i : ℕ => (i : ℝ)) i).coeff k|

theorem rowWeight_nonneg (d k : ℕ) : 0 ≤ rowWeight d k := by
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem interpolate_coeff (hp : p.natDegree ≤ d)
    (h : ∀ i ∈ range (d + 1), |p.eval (i : ℝ)| ≤ F) (k : ℕ) :
    |p.coeff k| ≤ rowWeight d k * F := by
  have hin : Set.InjOn (fun i : ℕ => (i : ℝ)) (range (d + 1) : Set ℕ) :=
    fun i _ j _ he => Nat.cast_injective (R := ℝ) he
  have hd : p.degree < ((range (d + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  rw [Lagrange.eq_interpolate hin hd, Lagrange.interpolate_apply, finsetSum_coeff,
    rowWeight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [coeff_C_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem shift_top (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff d = p.coeff d := by
  have hd : (hasseDeriv d p).natDegree < 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  rw [taylor_coeff, eval_eq_sum_range' hd]
  simp [hasseDeriv_coeff]

theorem shift_next (hd : 1 ≤ d) (hp : p.natDegree ≤ d) (x : ℝ) :
    (taylor x p).coeff (d - 1) = p.coeff (d - 1) + d * p.coeff d * x := by
  have hn : (hasseDeriv (d - 1) p).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
  have he : d.choose (d - 1) = d := by
    have h := Nat.choose_succ_self_right (d - 1)
    rw [Nat.sub_add_cancel hd] at h
    exact h
  rw [taylor_coeff, eval_eq_sum_range' hn]
  simp [sum_range_succ, hasseDeriv_coeff, show 1 + (d - 1) = d by omega, he]

/-- Error polynomial after removing the prescribed affine drift. -/
def chartError (p q : ℝ[X]) (Δ s b : ℝ) : ℝ[X] :=
  p - taylor (-Δ) q - C b - C s * X

theorem chartError_eval (p q : ℝ[X]) (Δ s b x : ℝ) :
    (chartError p q Δ s b).eval x = p.eval x - q.eval (x - Δ) - b - s * x := by
  simp only [chartError, eval_sub, taylor_eval, eval_C, eval_mul, eval_X, ← sub_eq_add_neg]

theorem chartError_degree (hd : 2 ≤ d) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).natDegree ≤ d := by
  have hlin : (C s * X : ℝ[X]).natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X]
    omega
  have hc : (C b).natDegree ≤ d := by simp
  have ht : (taylor (-Δ) q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [chartError, natDegree_sub_le_iff_left hlin, natDegree_sub_le_iff_left hc,
    natDegree_sub_le_iff_left ht]
  exact hp

theorem chartError_top (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff d = p.coeff d - q.coeff d := by
  simp [chartError, shift_top hq, coeff_C, coeff_C_mul, coeff_X,
    show d ≠ 0 by omega, show 1 ≠ d by omega]

theorem chartError_next (hd : 2 ≤ d) (hq : q.natDegree ≤ d) :
    (chartError p q Δ s b).coeff (d - 1) =
      p.coeff (d - 1) - q.coeff (d - 1) + d * q.coeff d * Δ - (if d = 2 then s else 0) := by
  rw [chartError, coeff_sub, coeff_sub, coeff_sub, shift_next (by omega) hq,
    coeff_C_mul, coeff_X, coeff_C]
  by_cases h : d = 2
  · subst d
    norm_num
    ring
  · simp only [ite_eq_right h, ite_eq_right (show d - 1 ≠ 0 by omega),
      ite_eq_right (show 1 ≠ d - 1 by omega)]
    ring

end Chowla.PrimeTwist.Spectrum
