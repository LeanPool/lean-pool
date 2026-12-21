/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.FCoeff.PositiveTail2
import LeanPool.KPZDirectedLandscape.TASEP.FDiff.FactorialBound
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Continuity and the time recurrence of Schütz (2.12). The signed-time
factorial series allows differentiation on a real open interval, even at zero. -/

public section

open Set Filter
open scoped BigOperators NNReal Topology

namespace KPZDirectedLandscape.TASEP

private noncomputable def schutzFactorialDerivative (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => schutzFactorialTerm s m

private theorem hasDerivAt_schutzFactorialTerm (m : ℕ) (s : ℝ) :
    HasDerivAt (fun t => schutzFactorialTerm t m) (schutzFactorialDerivative s m) s := by
  cases m with
  | zero =>
    simpa only [schutzFactorialTerm, schutzFactorialDerivative, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using hasDerivAt_const s (1 : ℝ)
  | succ m =>
    have h := (hasDerivAt_pow (m + 1) s).div_const (((m + 1).factorial : ℕ) : ℝ)
    convert h using 1
    · rfl
    · change s ^ m / (m.factorial : ℝ) =
        ((m + 1 : ℕ) : ℝ) * s ^ (m + 1 - 1) / (((m + 1).factorial : ℕ) : ℝ)
      rw [Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

private theorem hasDerivAt_schutzExpNeg (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
  simpa only [mul_neg, mul_one, Function.comp_def] using
    (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg' s)

private theorem hasDerivAt_schutzPoissonCoeff (d : ℤ) (s : ℝ) :
    HasDerivAt (fun t => poissonCoeff t d) (poissonCoeff s (d - 1) - poissonCoeff s d) s := by
  by_cases hd : 0 ≤ d
  · have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have hprev : poissonCoeff s (d - 1) =
        Real.exp (-s) * schutzFactorialDerivative s d.toNat := by
      cases hm : d.toNat with
      | zero =>
        have hd' : d = 0 := by omega
        rw [hd', sub_eq_add_neg, zero_add, poissonCoeff, ite_eq_right (by omega : ¬ 0 ≤ (-1 : ℤ)),
          schutzFactorialDerivative, mul_zero]
      | succ m =>
        have hd' : d - 1 = (m : ℤ) := by omega
        rw [hd', schutzFactorialDerivative, poissonCoeff_nat_eq_schutzFactorialTerm]
    have hf (t : ℝ) : poissonCoeff t d = Real.exp (-t) * schutzFactorialTerm t d.toNat :=
      hcast ▸ poissonCoeff_nat_eq_schutzFactorialTerm t d.toNat
    simp_rw [hf, hprev]
    convert (hasDerivAt_schutzExpNeg s).mul (hasDerivAt_schutzFactorialTerm d.toNat s) using 1
    ring
  · have hd' : ¬ 0 ≤ d - 1 := by omega
    simpa only [poissonCoeff, ite_eq_right hd, ite_eq_right hd', sub_zero] using
      hasDerivAt_const s (0 : ℝ)

private theorem hasDerivAt_schutzF_nonpos_real (n : ℤ) (d : ℤ) (s : ℝ) :
    HasDerivAt (fun t => ∑ j ∈ Finset.range ((-n).toNat + 1),
      (-1 : ℝ) ^ j * ((-n).toNat.choose j : ℝ) * poissonCoeff t (d + j))
      ((∑ j ∈ Finset.range ((-n).toNat + 1),
        (-1 : ℝ) ^ j * ((-n).toNat.choose j : ℝ) * poissonCoeff s (d - 1 + j)) -
       (∑ j ∈ Finset.range ((-n).toNat + 1),
        (-1 : ℝ) ^ j * ((-n).toNat.choose j : ℝ) * poissonCoeff s (d + j))) s := by
  have hj (j : ℕ) : d + (j : ℤ) - 1 = d - 1 + j := by omega
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← hj]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_schutzPoissonCoeff (d + j) s).const_mul _

private theorem schutzPositiveWeight_succ (n : ℕ+) (d : ℤ) (m : ℕ) :
    schutzPositiveWeight n d (m + 1) = schutzPositiveWeight n (d - 1) m := by
  have h₁ : (d ≤ ((m + 1 : ℕ) : ℤ)) = (d - 1 ≤ (m : ℤ)) := propext (by omega)
  have h₂ : ((m + 1 : ℕ) : ℤ) - d = (m : ℤ) - (d - 1) := by omega
  simp only [schutzPositiveWeight, h₁, h₂]

private theorem abs_schutzPositiveTerm_le (n : ℕ+) (d : ℤ) {s R : ℝ} (h : |s| ≤ R) (m : ℕ) :
    |schutzFactorialTerm s m * schutzPositiveWeight n d m| ≤
      ((1 + d.natAbs : ℕ) : ℝ) ^ (n.val - 1) *
        ((1 + (m : ℝ)) ^ (n.val - 1) * schutzFactorialTerm R m) := by
  rw [abs_mul, abs_of_nonneg (schutzPositiveWeight_nonneg n d m), mul_comm
    (|schutzFactorialTerm s m|), ← mul_assoc]
  exact mul_le_mul (schutzPositiveWeight_le n d m) (abs_schutzFactorialTerm_le h m)
    (abs_nonneg _) (by positivity)

private noncomputable def schutzPositiveSeries (n : ℕ+) (d : ℤ) (s : ℝ) : ℝ :=
  ∑' m : ℕ, schutzFactorialTerm s m * schutzPositiveWeight n d m

private theorem summable_schutzPositiveTerm (n : ℕ+) (d : ℤ) (s : ℝ) :
    Summable (fun m => schutzFactorialTerm s m * schutzPositiveWeight n d m) :=
  ((summable_schutzFactorialTerm_weighted (abs_nonneg s) (n.val - 1)).mul_left
    (((1 + d.natAbs : ℕ) : ℝ) ^ (n.val - 1))).of_norm_bounded
    (fun m => (Real.norm_eq_abs _).trans_le (abs_schutzPositiveTerm_le n d le_rfl m))

private theorem hasDerivAt_schutzPositiveSeries (n : ℕ+) (d : ℤ) (s : ℝ) :
    HasDerivAt (schutzPositiveSeries n d) (schutzPositiveSeries n (d - 1) s) s := by
  let R := |s| + 1
  let B : ℕ → ℝ
    | 0 => 0
    | m + 1 => ((1 + (d - 1).natAbs : ℕ) : ℝ) ^ (n.val - 1) *
        ((1 + (m : ℝ)) ^ (n.val - 1) * schutzFactorialTerm R m)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs : s ∈ Ioo (-R) R := abs_lt.mp (lt_add_one _)
  have hB : Summable B := (summable_nat_add_iff 1).mp
    ((summable_schutzFactorialTerm_weighted hR (n.val - 1)).mul_left _)
  have hbound (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      ‖schutzFactorialDerivative t m * schutzPositiveWeight n d m‖ ≤ B m := by
    cases m with
    | zero => simp only [schutzFactorialDerivative, zero_mul, norm_zero, B, le_refl]
    | succ m =>
      rw [schutzFactorialDerivative, schutzPositiveWeight_succ, Real.norm_eq_abs]
      exact abs_schutzPositiveTerm_le n (d - 1) (abs_lt.mpr ht).le m
  have h := hasDerivAt_tsum_of_isPreconnected hB isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun m t _ => (hasDerivAt_schutzFactorialTerm m t).mul_const (schutzPositiveWeight n d m))
    hbound hs (summable_schutzPositiveTerm n d s) hs
  have hd := hB.of_norm_bounded (fun m => hbound m s hs)
  rw [hd.tsum_eq_zero_add] at h
  unfold schutzPositiveSeries
  simpa only [schutzFactorialDerivative, zero_mul, zero_add, schutzPositiveWeight_succ] using h

private theorem schutzF_pos_eq_schutzPositiveSeries (n : ℕ+) (d : ℤ) (t : ℝ≥0) :
    schutzF (n.val : ℤ) t d = Real.exp (-(t : ℝ)) * schutzPositiveSeries n d t := by
  have h := (summable_schutzPositiveTerm n d (t : ℝ)).hasSum.mul_left (Real.exp (-(t : ℝ)))
  refine (hasSum_schutzF_pos n t d).unique (h.congr_fun ?_)
  intro m
  rw [schutzPositiveWeight, poissonCoeff_nat_eq_schutzFactorialTerm]
  split <;> simp only [mul_assoc, mul_zero]

private theorem hasDerivAt_schutzF_pos_real (n : ℕ+) (d : ℤ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) * schutzPositiveSeries n d t)
      (Real.exp (-s) * schutzPositiveSeries n (d - 1) s -
        Real.exp (-s) * schutzPositiveSeries n d s) s := by
  convert (hasDerivAt_schutzExpNeg s).mul (hasDerivAt_schutzPositiveSeries n d s) using 1
  ring

theorem continuous_schutzF (n d : ℤ) : Continuous (fun t : ℝ≥0 => schutzF n t d) := by
  by_cases hn : n ≤ 0
  · simp_rw [schutzF_nonpos_def hn]
    exact (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_schutzF_nonpos_real n d s).continuousAt).comp NNReal.continuous_coe
  · let p : ℕ+ := ⟨n.toNat, by omega⟩
    have hp : (p.val : ℤ) = n := by dsimp [p]; omega
    simp_rw [← hp, schutzF_pos_eq_schutzPositiveSeries]
    exact (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_schutzF_pos_real p d s).continuousAt).comp NNReal.continuous_coe

theorem hasDerivAt_schutzF (n d : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => schutzF n s.toNNReal d)
      (schutzF n t.toNNReal (d - 1) - schutzF n t.toNNReal d) t := by
  by_cases hn : n ≤ 0
  · simp_rw [schutzF_nonpos_def hn]
    rw [Real.coe_toNNReal _ ht.le]
    apply (hasDerivAt_schutzF_nonpos_real n d t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.coe_toNNReal _ (le_of_lt hs)]
  · let p : ℕ+ := ⟨n.toNat, by omega⟩
    have hp : (p.val : ℤ) = n := by dsimp [p]; omega
    simp_rw [← hp, schutzF_pos_eq_schutzPositiveSeries]
    rw [Real.coe_toNNReal _ ht.le]
    apply (hasDerivAt_schutzF_pos_real p d t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.coe_toNNReal _ (le_of_lt hs)]

end KPZDirectedLandscape.TASEP
