/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! The integer binomial series and its radial majorant on a circle inside the unit disk. -/

public section

open Set Filter
open scoped BigOperators Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private noncomputable def signedChoose (d : ℤ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * polyChoose d j

open Classical in
private theorem signedChoose_succ (d : ℤ) (j : ℕ) :
    signedChoose d (j + 1) = signedChoose (d + 1) (j + 1) + signedChoose d j := by
  simp only [signedChoose, polyChoose_pascal, pow_succ]
  ring

open Classical in
private theorem signedChoose_neg (k j : ℕ) :
    signedChoose (-(k : ℤ) - 1) j = ((j + k).choose k : ℝ) := by
  induction j generalizing k with
  | zero => simp [signedChoose, polyChoose]
  | succ j ih =>
    induction k with
    | zero =>
      have hz : signedChoose (0 : ℤ) (j + 1) = 0 := by
        change signedChoose ((0 : ℕ) : ℤ) (j + 1) = 0
        rw [signedChoose, polyChoose_natCast, Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ j),
          Nat.cast_zero, mul_zero]
      have h : signedChoose (-1) (j + 1) = signedChoose (-1) j := by
        simpa only [neg_add_cancel, hz, zero_add] using signedChoose_succ (-1) j
      simpa only [Nat.cast_zero, neg_zero, zero_sub, Nat.add_zero, Nat.choose_zero_right,
        Nat.cast_one, h] using ih 0
    | succ k hk =>
      rw [signedChoose_succ, show -((k + 1 : ℕ) : ℤ) - 1 + 1 = -(k : ℤ) - 1 by omega,
        hk, ih]
      rw [show j + 1 + (k + 1) = (j + (k + 1)) + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add, show j + (k + 1) = j + 1 + k by omega]

open Classical in
private theorem discrete_signed_choose_complex_neg (k j : ℕ) :
    (-1 : ℂ) ^ j * (polyChoose (-(k : ℤ) - 1) j : ℂ) = ((j + k).choose k : ℂ) := by
  simpa only [signedChoose, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast] using congrArg Complex.ofReal (signedChoose_neg k j)

open Classical in
private theorem discrete_small_circle_binomial_nat (z : ℂ) (k : ℕ) :
    HasSum (fun j : ℕ => (-1 : ℂ) ^ j * (polyChoose (k : ℤ) j : ℂ) * z ^ j)
      ((1 - z) ^ k) := by
  simp only [polyChoose_natCast, Complex.ofReal_natCast]
  rw [sub_eq_add_neg, neg_eq_neg_one_mul z, add_comm, add_pow]
  let f := fun j : ℕ => (-1 : ℂ) ^ j * (k.choose j : ℂ) * z ^ j
  have hs : HasSum f (∑ j ∈ Finset.range (k + 1), f j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' : k < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp only [f, Nat.choose_eq_zero_of_lt hj', Nat.cast_zero, mul_zero, zero_mul]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, mul_pow, one_pow, mul_one]
  ring

open Classical in
theorem hasSum_discrete_small_circle_binomial {z : ℂ} (hz : ‖z‖ < 1) (d : ℤ) :
    HasSum (fun j : ℕ => (-1 : ℂ) ^ j * (polyChoose d j : ℂ) * z ^ (j : ℤ))
      ((1 - z) ^ d) := by
  cases d with
  | ofNat k =>
    rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
    exact discrete_small_circle_binomial_nat z k
  | negSucc k =>
    have hd : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    have hc : Int.negSucc k = -(k : ℤ) - 1 := by omega
    simp only [hc, discrete_signed_choose_complex_neg, zpow_natCast]
    rw [← hc, hd, zpow_neg, zpow_natCast]
    cases k with
    | zero => simpa using hasSum_geometric_of_norm_lt_one hz
    | succ k => simpa only [one_div] using hasSum_choose_mul_geometric_of_norm_lt_one (k + 1) hz

open Classical in
theorem summable_discrete_small_circle_binomial {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (d : ℤ) :
    Summable (fun j : ℕ => ‖(-1 : ℂ) ^ j * (polyChoose d j : ℂ)‖ * r ^ (j : ℤ)) := by
  cases d with
  | ofNat k =>
    apply HasSum.summable
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (k + 1)) (fun j hj => ?_)
    have hj' : k < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    rw [show Int.ofNat k = (k : ℤ) from rfl, polyChoose_natCast, Nat.choose_eq_zero_of_lt hj',
      Nat.cast_zero, Complex.ofReal_zero, mul_zero, norm_zero, zero_mul]
  | negSucc k =>
    have hc : Int.negSucc k = -(k : ℤ) - 1 := by omega
    have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
    simpa only [hc, discrete_signed_choose_complex_neg, Complex.norm_natCast, zpow_natCast] using
      summable_choose_mul_geometric_of_norm_lt_one k hn

end KPZDirectedLandscape.TASEP
