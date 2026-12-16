/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-! Dyadic budgets and the deterministic sum estimate on paths with few exceedances. -/

public section

namespace FPPLattice

open scoped BigOperators

/-- A positive budget is bounded above by a power of two less than twice the budget. -/
theorem int_sparse_exists_dyadic (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := by
  refine ⟨Nat.clog 2 n, Nat.le_pow_clog (by decide) n, ?_⟩
  by_cases hn' : 1 < n
  · have h := Nat.pow_pred_clog_lt_self 2 hn'
    change 2 ^ (Nat.clog 2 n - 1) < n at h
    have hc : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using hn')
    have he : Nat.clog 2 n = Nat.clog 2 n - 1 + 1 := by omega
    calc
      2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
        conv_lhs => rw [he, pow_succ]
      _ < 2 * n := by omega
  · have he : n = 1 := by omega
    simp [he]

private theorem sparse_le_dyadic_sum {x V : ℝ} (hV : 0 ≤ V) (N : ℕ)
    (hx : x ≤ V * 2 ^ N) :
    x ≤ V + ∑ m ∈ Finset.range N, if V * 2 ^ m < x then 2 * (V * 2 ^ m) else 0 := by
  induction N with
  | zero => simpa using hx
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : V * 2 ^ N < x
    · rw [ite_eq_left h]
      have hp : 0 ≤ ∑ m ∈ Finset.range N, if V * 2 ^ m < x then 2 * (V * 2 ^ m) else 0 :=
        Finset.sum_nonneg fun m _ ↦ by split <;> positivity
      rw [pow_succ] at hx
      linarith only [hx, hp, hV]
    · rw [ite_eq_right h, add_zero]
      exact ih (le_of_not_gt h)

/-- A bound on the number of exceedances at each dyadic level controls the path sum. -/
theorem int_sparse_sum_le {k : ℕ} (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j)
    {V D : ℝ} (hV : 0 < V) (hD : 0 ≤ D)
    (hcount : ∀ m : ℕ, ((Finset.univ.filter (fun j ↦ V * 2 ^ m < x j)).card : ℝ) ≤
      D / (V * 2 ^ m) ^ 3) :
    ∑ j, x j ≤ V * k + 4 * D / V ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ j, x j) / V) (by norm_num : (1 : ℝ) < 2)
  have hN' : ∀ j, x j ≤ V * 2 ^ N := fun j ↦
    (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)).trans
      ((div_lt_iff₀ hV).mp hN |>.le.trans_eq (mul_comm _ _))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ sparse_le_dyadic_sum hV.le N (hN' j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (k : ℝ), Finset.sum_comm] at hs
  refine hs.trans (add_le_add_right ?_ _)
  have hb (m : ℕ) :
      (∑ j : Fin k, if V * 2 ^ m < x j then 2 * (V * 2 ^ m) else 0) ≤
        (2 * D / V ^ 2) * (1 / (2 : ℝ)) ^ m := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hv : 0 < V * (2 : ℝ) ^ m := by positivity
    calc
      _ ≤ (D / (V * 2 ^ m) ^ 3) * (2 * (V * 2 ^ m)) :=
        mul_le_mul_of_nonneg_right (hcount m) (by positivity)
      _ = (2 * D / V ^ 2) * (1 / (4 : ℝ)) ^ m := by
        rw [div_pow, one_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, pow_right_comm]
        field_simp
      _ ≤ _ := by
        gcongr
        norm_num
  calc
    _ ≤ ∑ m ∈ Finset.range N, (2 * D / V ^ 2) * (1 / (2 : ℝ)) ^ m :=
      Finset.sum_le_sum fun m _ ↦ hb m
    _ = (2 * D / V ^ 2) * ∑ m ∈ Finset.range N, (1 / (2 : ℝ)) ^ m := by
      rw [Finset.mul_sum]
    _ ≤ (2 * D / V ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = _ := by ring

end FPPLattice
