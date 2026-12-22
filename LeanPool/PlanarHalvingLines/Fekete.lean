/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.PlanarHalvingLines.Exponent

/-! # From scale bounds to uniform power bounds -/

@[expose] public section

namespace Halving

theorem A_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : A n ≤ A m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (A_succ_le (le_trans hm hmn)).trans ih

theorem A_pow_le {l : ℕ} (hl : 1 ≤ l) (j : ℕ) : A (l ^ j) ≤ (A l) ^ j := by
  induction j with
  | zero => simpa using A_le_one (le_refl 1)
  | succ j ih =>
    rw [pow_succ, pow_succ]
    calc A (l ^ j * l) ≤ A (l ^ j) * A l := A_mul_le (Nat.one_le_pow _ _ hl) hl
      _ ≤ (A l) ^ j * A l := mul_le_mul_of_nonneg_right ih (A_nonneg l)

theorem A_bound_of_core
    (hcore : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → A m ≤ C * (m : ℝ) ^ (-(1 - ε)) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, one_pos, fun m hm => ?_⟩
    have h1 := A_le_one hm
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ (-(1 - ε)) :=
      Real.one_le_rpow (by exact_mod_cast hm) (by linarith)
    linarith
  · have hε1 : ε < 1 := not_le.mp hε1
    obtain ⟨l, hl2, hl⟩ := hcore ε hε
    have hl1 : 1 ≤ l := by omega
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    refine ⟨(l : ℝ) ^ (1 - ε), Real.rpow_pos_of_pos hl0 _, fun m hm => ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hj1 : l ^ Nat.log l m ≤ m := Nat.pow_log_le_self l (by omega)
    have hj2 : m < l ^ (Nat.log l m + 1) := Nat.lt_pow_succ_log_self (by omega) m
    set j := Nat.log l m with hj
    have h1 : A m ≤ A (l ^ j) := A_anti (Nat.one_le_pow _ _ hl1) hj1
    have h2 : A (l ^ j) ≤ (A l) ^ j := A_pow_le hl1 j
    have h3 : (A l) ^ j ≤ ((l : ℝ) ^ (-(1 - ε))) ^ j :=
      pow_le_pow_left₀ (A_nonneg l) hl j
    have h4 : ((l : ℝ) ^ (-(1 - ε))) ^ j = (l : ℝ) ^ (-(1 - ε) * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    have hpos : 0 < (l : ℝ) ^ (j + 1) := pow_pos hl0 _
    have h5 : ((l : ℝ) ^ (j + 1)) ^ (-(1 - ε)) ≤ (m : ℝ) ^ (-(1 - ε)) := by
      apply Real.rpow_le_rpow_of_nonpos hm0
      · exact_mod_cast hj2.le
      · linarith
    have h6 : ((l : ℝ) ^ (j + 1)) ^ (-(1 - ε)) = (l : ℝ) ^ (-(1 - ε) * (j + 1 : ℕ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, mul_comm]
    have h7 : (l : ℝ) ^ (-(1 - ε) * j) = (l : ℝ) ^ (1 - ε) * (l : ℝ) ^ (-(1 - ε) * (j +
        1 : ℕ)) := by
      rw [← Real.rpow_add hl0]
      congr 1
      push_cast
      ring
    calc A m ≤ (l : ℝ) ^ (-(1 - ε) * j) := h1.trans (h2.trans (h3.trans h4.le))
      _ = (l : ℝ) ^ (1 - ε) * (l : ℝ) ^ (-(1 - ε) * (j + 1 : ℕ)) := h7
      _ ≤ (l : ℝ) ^ (1 - ε) * (m : ℝ) ^ (-(1 - ε)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hl0 _).le
        rw [← h6]; exact h5

end Halving
