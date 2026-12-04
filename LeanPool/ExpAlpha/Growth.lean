/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sequence of positive integers of polynomial growth has consecutive terms of ratio close to 1
(paper, Lemma 3.5).
-/

@[expose] public section

namespace ExpAlpha

theorem exists_ratio_close (a : ℕ → ℕ) (k : ℕ) (hpos : 0 < a 0)
    (hbound : ∀ N, a N ≤ (N + 1) ^ k) (η : ℝ) (hη : 0 < η) :
    ∃ N, 1 ≤ N ∧ (1 - η) * (a N : ℝ) ≤ (a (N - 1) : ℝ) := by
  by_cases hη1 : 1 ≤ η
  · refine ⟨1, le_refl 1, ?_⟩
    have h : (1 - η) * (a 1 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h.trans (Nat.cast_nonneg _)
  · have hq1 : 1 - η < 1 := by linarith
    have hq0 : 0 < 1 - η := by linarith [lt_of_not_ge hη1]
    by_contra hcon
    have hstep : ∀ N, 1 ≤ N → (a (N - 1) : ℝ) < (1 - η) * (a N : ℝ) := by
      intro N hN
      by_contra h
      exact hcon ⟨N, hN, not_lt.mp h⟩
    have hgrow : ∀ N, (a 0 : ℝ) ≤ (1 - η) ^ N * (a N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 := hstep (N + 1) (by omega)
        rw [Nat.add_sub_cancel] at h1
        calc (a 0 : ℝ) ≤ (1 - η) ^ N * (a N : ℝ) := ih
          _ ≤ (1 - η) ^ N * ((1 - η) * (a (N + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_of_lt h1) (pow_nonneg hq0.le N)
          _ = (1 - η) ^ (N + 1) * (a (N + 1) : ℝ) := by ring
    have hr : 1 < (1 - η)⁻¹ := by
      by_contra h
      have h' : (1 - η)⁻¹ ≤ 1 := not_lt.mp h
      have h2 := mul_le_mul_of_nonneg_left h' hq0.le
      have h3 : (1 - η) * (1 - η)⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
      linarith
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k hr
    have hev := (ht.eventually (gt_mem_nhds hq0)).and (Filter.eventually_ge_atTop 1)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    have e1 : (n : ℝ) ^ k / ((1 - η)⁻¹) ^ n = (n : ℝ) ^ k * (1 - η) ^ n := by
      rw [inv_pow, div_inv_eq_mul]
    rw [e1] at hn1
    have e2 : n - 1 + 1 = n := by omega
    have hb := hbound (n - 1)
    rw [e2] at hb
    have hb' : (a (n - 1) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hb
    have hg := hgrow (n - 1)
    have hq_pow : (1 - η) ^ n = (1 - η) ^ (n - 1) * (1 - η) := by
      rw [← pow_succ, e2]
    have ha0 : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hpos
    have h3 : (1 : ℝ) ≤ (1 - η) ^ (n - 1) * (n : ℝ) ^ k :=
      ha0.trans (hg.trans (mul_le_mul_of_nonneg_left hb' (pow_nonneg hq0.le _)))
    have h4 : (1 - η) ≤ ((1 - η) ^ (n - 1) * (n : ℝ) ^ k) * (1 - η) :=
      le_mul_of_one_le_left hq0.le h3
    rw [hq_pow] at hn1
    have h5 : (n : ℝ) ^ k * ((1 - η) ^ (n - 1) * (1 - η))
        = ((1 - η) ^ (n - 1) * (n : ℝ) ^ k) * (1 - η) := by ring
    linarith

end ExpAlpha
