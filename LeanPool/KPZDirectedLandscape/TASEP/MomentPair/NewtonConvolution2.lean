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
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Moments
import LeanPool.KPZDirectedLandscape.TASEP.PsiR.SignedConvolution
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Composition of signed Poisson moments on a polynomial, with an absolute bound
before regrouping the double series by the total shift. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem phi_abs_poisson_nat (t : ℝ) (m : ℕ) :
    |poissonCoeff t m| = Real.exp (|t| - t) * poissonCoeff |t| m := by
  have he : Real.exp (|t| - t) * Real.exp (-|t|) = Real.exp (-t) := by
    rw [← Real.exp_add, show |t| - t + -|t| = -t by ring]
  simp only [poissonCoeff, Int.natCast_nonneg, ite_true, Int.toNat_natCast, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [← he]
  ring

private theorem phi_poisson_nat_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    0 ≤ poissonCoeff t m := by
  simp only [poissonCoeff, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht _)) (Nat.cast_nonneg _)

private theorem phi_poisson_double_fiber (s t : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ Finset.antidiagonal n,
      poissonCoeff t u.2 * poissonCoeff s u.1 * b (u.1 + u.2)) =
        poissonCoeff (t + s) n * b n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m l => poissonCoeff t l * poissonCoeff s m * b (m + l))]
  rw [← poissonCoeff_sum_mul_nat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [Nat.add_comm m, Nat.sub_add_cancel h]

private theorem phi_abs_poisson_double_fiber (s t : ℝ) (b : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ Finset.antidiagonal n,
      |poissonCoeff t u.2 * poissonCoeff s u.1 * b (u.1 + u.2)|) =
      (Real.exp (|t| - t) * Real.exp (|s| - s)) * |poissonCoeff (|t| + |s|) n * b n| := by
  simp_rw [abs_mul, phi_abs_poisson_nat t, phi_abs_poisson_nat s]
  calc
    _ = (Real.exp (|t| - t) * Real.exp (|s| - s)) *
        ∑ u ∈ Finset.antidiagonal n,
          poissonCoeff |t| u.2 * poissonCoeff |s| u.1 * |b (u.1 + u.2)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [phi_poisson_double_fiber |s| |t| (fun m => |b m|) n,
        abs_of_nonneg (phi_poisson_nat_nonneg (add_nonneg (abs_nonneg t) (abs_nonneg s)) n)]

private theorem phi_hasSum_poisson_product (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d)
    (s t : ℝ) (z : ℤ) :
    HasSum (fun u : ℕ × ℕ => poissonCoeff t u.2 * poissonCoeff s u.1 *
        p.eval ((z : ℝ) + (u.1 + u.2 : ℕ)))
      (newtonPoisson d (t + s) (fun w : ℤ => p.eval (w : ℝ)) z) := by
  let b (n : ℕ) := p.eval ((z : ℝ) + n)
  let a (u : Σ n : ℕ, Finset.antidiagonal n) :=
    poissonCoeff t (u.2 : ℕ × ℕ).2 * poissonCoeff s (u.2 : ℕ × ℕ).1 *
      b ((u.2 : ℕ × ℕ).1 + (u.2 : ℕ × ℕ).2)
  have habs : Summable (fun u => |a u|) := by
    refine (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨?_, ?_⟩
    · intro n
      exact (hasSum_fintype _).summable
    · have h := (hasSum_newtonPoisson p d hp (|t| + |s|) z).2.mul_left
        (Real.exp (|t| - t) * Real.exp (|s| - s))
      refine h.congr (fun n => ?_)
      rw [tsum_fintype]
      exact ((Finset.sum_finset_coe
        (fun u : ℕ × ℕ => |poissonCoeff t u.2 * poissonCoeff s u.1 * b (u.1 + u.2)|)
        (Finset.antidiagonal n)).trans (phi_abs_poisson_double_fiber s t b n)).symm
  have ha : HasSum a (newtonPoisson d (t + s) (fun w : ℤ => p.eval (w : ℝ)) z) := by
    refine HasSum.sigma_of_hasSum (g := fun n : ℕ => poissonCoeff (t + s) n * b n)
      (hasSum_newtonPoisson p d hp (t + s) z).1 ?_ habs.of_abs
    intro n
    have heq : (∑ u : Finset.antidiagonal n, a ⟨n, u⟩) =
        poissonCoeff (t + s) n * b n :=
      (Finset.sum_finset_coe
        (fun u : ℕ × ℕ => poissonCoeff t u.2 * poissonCoeff s u.1 * b (u.1 + u.2))
        (Finset.antidiagonal n)).trans (phi_poisson_double_fiber s t b n)
    rw [← heq]
    exact hasSum_fintype _
  exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mp ha

/-- Two finite Newton moment operators compose by adding their signed times.
The proof groups the absolutely summable double series into finite diagonals. -/
theorem phi_hasSum_poisson_newton (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d)
    (s t : ℝ) (z : ℤ) :
    HasSum (fun m : ℕ => poissonCoeff s m *
        newtonPoisson d t (fun w : ℤ => p.eval (w : ℝ)) (z + m))
      (newtonPoisson d (t + s) (fun w : ℤ => p.eval (w : ℝ)) z) := by
  refine (phi_hasSum_poisson_product p d hp s t z).prod_fiberwise ?_
  intro m
  have h := (hasSum_newtonPoisson p d hp t (z + m)).1.mul_left (poissonCoeff s m)
  refine h.congr_fun fun l => ?_
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, ← add_assoc, ← mul_assoc]
  rw [mul_comm (poissonCoeff t l)]

theorem phi_newtonPoisson_zero (d : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    newtonPoisson d 0 f z = f z := by
  unfold newtonPoisson
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [zero_pow hj, zero_div, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

end KPZDirectedLandscape.TASEP
