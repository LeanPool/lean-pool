/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.Interval

/-! Composition counts and the convolution of the positive geometric walk powers. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- Count compositions of a descent by splitting the excess over the minimum descent.
The two groups contain `m + 1` and `n + 1` positive increments. -/
private theorem sum_choose_compositions (m n d : ℕ) :
    (∑ p ∈ Finset.antidiagonal d, (m + p.1).choose m * (n + p.2).choose n) =
      (m + n + 1 + d).choose (m + n + 1) := by
  let count (k e : ℕ) :=
    ∑ p ∈ Finset.antidiagonal e, (k + p.1).choose k * (n + p.2).choose n
  change count m d = _
  induction m generalizing d with
  | zero =>
    simp only [count, Nat.choose_zero_right, one_mul, Nat.zero_add]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p => (n + p.2).choose n),
      ]
    change (∑ p ∈ Finset.antidiagonal d, (n + p.1).choose n) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i _ => (n + i).choose n)]
    simpa only [Nat.add_comm n, Nat.add_assoc, Nat.add_left_comm] using Nat.sum_range_add_choose d n
  | succ m hm =>
    induction d with
    | zero => simp [count]
    | succ d hd =>
      have hPascal (i : ℕ) :
          (m + 1 + (i + 1)).choose (m + 1) =
            (m + (i + 1)).choose m + (m + 1 + i).choose (m + 1) := by
        rw [show m + 1 + (i + 1) = (m + (i + 1)) + 1 by omega, Nat.choose_succ_succ,
          show m + (i + 1) = m + 1 + i by omega]
      have hSplit : count (m + 1) (d + 1) = count m (d + 1) + count (m + 1) d := by
        unfold count
        rw [Finset.Nat.sum_antidiagonal_succ (n := d), Finset.Nat.sum_antidiagonal_succ (n := d)]
        simp only [Nat.add_zero, Nat.choose_self, one_mul]
        simp_rw [hPascal, add_mul, Finset.sum_add_distrib, add_assoc]
      rw [hSplit, hm, hd]
      have h := Nat.choose_succ_succ (m + n + 1 + (d + 1)) (m + n + 1)
      simpa only [show m + 1 + n + 1 = (m + n + 1) + 1 by omega,
        show (m + n + 1 + 1) + d = m + n + 1 + (d + 1) by omega,
        show (m + n + 1 + 1) + (d + 1) = (m + n + 1 + (d + 1)) + 1 by omega] using h.symm

private theorem qPower_succ_of_descent (n i : ℕ) (x y : ℤ)
    (h : x - y = (n : ℤ) + 1 + (i : ℤ)) :
    qPower (n + 1) x y = (2 : ℝ) ^ (y - x) * ((n + i).choose n : ℝ) := by
  have hle : ((n + 1 : ℕ) : ℤ) ≤ x - y := by omega
  have hcast : x - y - 1 = ((n + i : ℕ) : ℤ) := by omega
  simp only [qPower, ite_eq_right (Nat.succ_ne_zero n), ite_eq_left hle,
    Nat.add_sub_cancel, hcast, polyChoose_natCast]

private theorem qPower_succ_of_short_descent (n : ℕ) (x y : ℤ)
    (h : x - y < (n : ℤ) + 1) : qPower (n + 1) x y = 0 := by
  have hlt : ¬ ((n + 1 : ℕ) : ℤ) ≤ x - y := by omega
  simp only [qPower, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right hlt]

private theorem qPower_succ_convolution (m n : ℕ) (x y : ℤ) :
    HasSum (fun z : ℤ => qPower (m + 1) x z * qPower (n + 1) z y)
      (qPower ((m + 1) + (n + 1)) x y) := by
  let s := Finset.Icc (y + (n : ℤ) + 1) (x - (m : ℤ) - 1)
  have hSupport : ∀ z ∉ s, qPower (m + 1) x z * qPower (n + 1) z y = 0 := by
    intro z hz
    change z ∉ Finset.Icc _ _ at hz
    rw [Finset.mem_Icc] at hz
    rcases not_and_or.mp hz with hl | hr
    · rw [qPower_succ_of_short_descent n z y (by omega), mul_zero]
    · rw [qPower_succ_of_short_descent m x z (by omega), zero_mul]
  have hSum : HasSum (fun z : ℤ => qPower (m + 1) x z * qPower (n + 1) z y)
      (∑ z ∈ s, qPower (m + 1) x z * qPower (n + 1) z y) :=
    hasSum_sum_of_ne_finset_zero hSupport
  by_cases h : (m : ℤ) + 1 + ((n : ℤ) + 1) ≤ x - y
  · let d := (x - y - ((m : ℤ) + 1 + ((n : ℤ) + 1))).toNat
    have hd : (d : ℤ) = x - y - ((m : ℤ) + 1 + ((n : ℤ) + 1)) :=
      Int.toNat_of_nonneg (by omega)
    have hReindex :
        (∑ p ∈ Finset.antidiagonal d, qPower (m + 1) x (x - (m : ℤ) - 1 - (p.1 : ℤ)) *
          qPower (n + 1) (x - (m : ℤ) - 1 - (p.1 : ℤ)) y) =
        ∑ z ∈ s, qPower (m + 1) x z * qPower (n + 1) z y := by
      refine Finset.sum_bij (fun p _ => x - (m : ℤ) - 1 - (p.1 : ℤ)) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_antidiagonal.mp hp
        change _ ∈ Finset.Icc _ _
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro p hp q hq hpq
        have hp' := Finset.mem_antidiagonal.mp hp
        have hq' := Finset.mem_antidiagonal.mp hq
        exact Prod.ext (by omega) (by omega)
      · intro z hz
        change z ∈ Finset.Icc _ _ at hz
        obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hz
        let i := (x - (m : ℤ) - 1 - z).toNat
        let j := (z - y - (n : ℤ) - 1).toNat
        have hi : (i : ℤ) = x - (m : ℤ) - 1 - z := Int.toNat_of_nonneg (by omega)
        have hj : (j : ℤ) = z - y - (n : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
        exact ⟨(i, j), Finset.mem_antidiagonal.mpr (by
          change i + j = d
          omega), by
          change x - (m : ℤ) - 1 - (i : ℤ) = z
          omega⟩
      · intro p hp
        rfl
    have hDescent : x - y = ((m + n + 1 : ℕ) : ℤ) + 1 + (d : ℤ) := by omega
    rw [show (m + 1) + (n + 1) = (m + n + 1) + 1 by omega,
      qPower_succ_of_descent (m + n + 1) d x y hDescent]
    rw [← hReindex] at hSum
    convert hSum using 1
    symm
    calc
      _ = ∑ p ∈ Finset.antidiagonal d,
          (2 : ℝ) ^ (y - x) * (((m + p.1).choose m * (n + p.2).choose n : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hp' := Finset.mem_antidiagonal.mp hp
        let z := x - (m : ℤ) - 1 - (p.1 : ℤ)
        change qPower (m + 1) x z * qPower (n + 1) z y = _
        have hm : x - z = (m : ℤ) + 1 + (p.1 : ℤ) := by
          dsimp [z]
          omega
        have hn : z - y = (n : ℤ) + 1 + (p.2 : ℤ) := by
          dsimp [z]
          omega
        rw [qPower_succ_of_descent m p.1 x z hm, qPower_succ_of_descent n p.2 z y hn,
          Nat.cast_mul, mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (z - x) + (y - z) = y - x by omega]
      _ = _ := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_choose_compositions]
  · have hs : s = ∅ := by
      apply Finset.Icc_eq_empty_of_lt
      omega
    rw [hs, Finset.sum_empty] at hSum
    rw [show (m + 1) + (n + 1) = (m + n + 1) + 1 by omega,
      qPower_succ_of_short_descent (m + n + 1) x y (by omega)]
    exact hSum

theorem qPower_convolution (m n : ℕ) (x y : ℤ) :
    HasSum (fun z : ℤ => qPower m x z * qPower n z y) (qPower (m + n) x y) := by
  cases m with
  | zero =>
    rw [Nat.zero_add]
    refine (hasSum_ite_eq x (qPower n x y)).congr_fun ?_
    intro z
    by_cases h : z = x
    · subst z
      simp [qPower]
    · have h' : x ≠ z := Ne.symm h
      simp [qPower, h, h']
  | succ m =>
    cases n with
    | zero =>
      rw [Nat.add_zero]
      refine (hasSum_ite_eq y (qPower (m + 1) x y)).congr_fun ?_
      intro z
      by_cases h : z = y
      · subst z
        simp [qPower]
      · simp [qPower, h]
    | succ n => exact qPower_succ_convolution m n x y

end KPZDirectedLandscape.TASEP
