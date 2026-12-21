/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients2
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.NewtonBasis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed Poisson moments of polynomials and absolute convergence. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem poissonCoeff_natCast (t : ℝ) (m : ℕ) :
    poissonCoeff t m = Real.exp (-t) * t ^ m / (m.factorial : ℝ) := by
  simp only [poissonCoeff, Int.natCast_nonneg, ite_true, Int.toNat_natCast]

private theorem poissonCoeff_mul_polyChoose_add (t : ℝ) (k j : ℕ) :
    poissonCoeff t (↑(k + j) : ℤ) * polyChoose (↑(k + j) : ℤ) j =
      (Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) * (t ^ k / (k.factorial : ℝ)) := by
  have hf : ((k + j).choose j : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((k + j).factorial : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have hc : ((k + j).choose j : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hf
    exact (by positivity : 0 < ((k + j).factorial : ℝ)).ne' hf.symm
  rw [poissonCoeff_natCast, polyChoose_natCast, pow_add, ← hf]
  field_simp [hc]

private theorem hasSum_poissonCoeff_mul_polyChoose (t : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ => poissonCoeff t m * polyChoose m j) (t ^ j / (j.factorial : ℝ)) := by
  have hprefix : (∑ m ∈ Finset.range j, poissonCoeff t m * polyChoose m j) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [polyChoose_natCast, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm), Nat.cast_zero,
      mul_zero]
  have htail : HasSum (fun k : ℕ => poissonCoeff t (↑(k + j) : ℤ) *
      polyChoose (↑(k + j) : ℤ) j) (t ^ j / (j.factorial : ℝ)) := by
    have hexp : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp t
    have hone : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hscale : (Real.exp (-t) * (t ^ j / (j.factorial : ℝ))) * Real.exp t =
        t ^ j / (j.factorial : ℝ) := by
      rw [mul_right_comm, hone, one_mul]
    rw [← hscale]
    exact (hexp.mul_left _).congr_fun (fun k => poissonCoeff_mul_polyChoose_add t k j)
  have h := (hasSum_nat_add_iff (f := fun m : ℕ => poissonCoeff t m * polyChoose m j) j).mp htail
  rwa [hprefix, add_zero] at h

private theorem abs_poissonCoeff_mul_polyChoose (t : ℝ) (m j : ℕ) :
    |poissonCoeff t m * polyChoose m j| =
      Real.exp (|t| - t) * (poissonCoeff |t| m * polyChoose m j) := by
  have hexp : Real.exp (|t| - t) * Real.exp (-|t|) = Real.exp (-t) := by
    rw [← Real.exp_add, sub_eq_add_neg, add_comm |t| (-t), add_neg_cancel_right]
  simp only [poissonCoeff_natCast, polyChoose_natCast, abs_mul, abs_div, abs_pow,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [← hexp]
  ring

theorem hasSum_newtonPoisson (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree ≤ d)
    (t : ℝ) (x : ℤ) :
    HasSum (fun m : ℕ => poissonCoeff t m * p.eval ((x : ℝ) + m))
      (newtonPoisson d t (fun z : ℤ => p.eval (z : ℝ)) x) ∧
    Summable (fun m : ℕ => |poissonCoeff t m * p.eval ((x : ℝ) + m)|) := by
  let c (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1),
    (-1 : ℝ) ^ (j - i) * (j.choose i : ℝ) * p.eval (↑(x + (i : ℤ)) : ℝ)
  let a (m j : ℕ) : ℝ := (poissonCoeff t m * polyChoose m j) * c j
  have hterm (m : ℕ) : poissonCoeff t m * p.eval ((x : ℝ) + m) =
      ∑ j ∈ Finset.range (d + 1), a m j := by
    have h := eval_eq_sum_polyChoose p d hd x (m : ℤ)
    rw [Int.cast_natCast] at h
    rw [h, Finset.mul_sum]
    simp only [a, c, mul_assoc]
  constructor
  · have hs (j : ℕ) : HasSum (fun m : ℕ => a m j) (t ^ j / (j.factorial : ℝ) * c j) :=
      (hasSum_poissonCoeff_mul_polyChoose t j).mul_right (c j)
    have h := hasSum_sum (s := Finset.range (d + 1)) (fun j _ => hs j)
    exact h.congr_fun hterm
  · have hs (j : ℕ) : HasSum (fun m : ℕ => |a m j|)
        ((Real.exp (|t| - t) * (|t| ^ j / (j.factorial : ℝ))) * |c j|) :=
      (((hasSum_poissonCoeff_mul_polyChoose |t| j).mul_left (Real.exp (|t| - t))).mul_right
        |c j|).congr_fun (fun m => by
          change |(poissonCoeff t m * polyChoose m j) * c j| = _
          rw [abs_mul, abs_poissonCoeff_mul_polyChoose])
    have h := hasSum_sum (s := Finset.range (d + 1)) (fun j _ => hs j)
    refine h.summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
    rw [hterm]
    exact Finset.abs_sum_le_sum_abs _ _

end KPZDirectedLandscape.TASEP
