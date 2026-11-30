/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# C145 root detection by the cubic moment

The extremal signed cubic moments of a normalized real port characterize
exactly the signed coordinate vectors.
-/

@[expose] public section

namespace C145.Pulse

open scoped BigOperators

private theorem abs_port_value_le_one {V : Type*} [Fintype V]
    (b : V → ℝ) (hnorm : ∑ v, b v ^ 2 = 1) (v : V) : |b v| ≤ 1 := by
  classical
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [one_pow, ← hnorm]
  exact Finset.single_le_sum (f := fun w : V => b w ^ 2)
    (fun w _ => sq_nonneg (b w)) (Finset.mem_univ v)

/-- The absolute cubic moment of a normalized real port is at most one. -/
theorem abs_sum_cube_le_one {V : Type*} [Fintype V]
    (b : V → ℝ) (hnorm : ∑ v, b v ^ 2 = 1) : |∑ v, b v ^ 3| ≤ 1 := by
  classical
  calc
    |∑ v, b v ^ 3| ≤ ∑ v, |b v ^ 3| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, b v ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg (b v))]
      exact mul_le_of_le_one_right (sq_nonneg (b v)) (abs_port_value_le_one b hnorm v)
    _ = 1 := hnorm

private theorem port_eq_coordinate_of_sum_cube_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] (b : V → ℝ) (hnorm : ∑ v, b v ^ 2 = 1)
    (hcube : ∑ v, b v ^ 3 = 1) :
    ∃ r, ∀ v, b v = if v = r then 1 else 0 := by
  have hle (v : V) : b v ≤ 1 := (le_abs_self (b v)).trans (abs_port_value_le_one b hnorm v)
  have hgap : ∀ v, b v ^ 2 * (1 - b v) = 0 := by
    have hsum : ∑ v, b v ^ 2 * (1 - b v) = 0 := by
      calc
        _ = ∑ v, (b v ^ 2 - b v ^ 3) := by
          apply Finset.sum_congr rfl
          intro v _
          ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hnorm, hcube, sub_self]
    intro v
    exact congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
      (fun w => mul_nonneg (sq_nonneg (b w)) (sub_nonneg.mpr (hle w)))).mp hsum) v
  have hvalues (v : V) : b v = 0 ∨ b v = 1 := by
    rcases mul_eq_zero.mp (hgap v) with hzero | hone
    · exact Or.inl (eq_zero_of_pow_eq_zero hzero)
    · exact Or.inr (sub_eq_zero.mp hone).symm
  obtain ⟨r, hr⟩ : ∃ r, b r = 1 := by
    by_contra! hall
    have hzero (v : V) : b v = 0 := (hvalues v).resolve_right (hall v)
    simp [hzero] at hnorm
  have hrest : ∑ v ∈ (Finset.univ : Finset V).erase r, b v ^ 2 = 0 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset V)
      (fun v => b v ^ 2) (Finset.mem_univ r)
    rw [hnorm, hr, one_pow] at h
    linarith
  refine ⟨r, fun v => ?_⟩
  by_cases hv : v = r
  · simpa [hv] using hr
  · have hsq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => sq_nonneg (b w))).mp hrest v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    simpa [hv] using eq_zero_of_pow_eq_zero hsq

/-- A unit real port has cube moment `σ ∈ {1, -1}` exactly at a coordinate
vector with the same sign. -/
theorem sum_cube_eq_sign_iff_signed_coordinate {V : Type*} [Fintype V]
    [DecidableEq V] (b : V → ℝ) (hnorm : ∑ v, b v ^ 2 = 1)
    (σ : ℝ) (hsign : σ = 1 ∨ σ = -1) :
    (∑ v, b v ^ 3 = σ) ↔ ∃ r, ∀ v, b v = if v = r then σ else 0 := by
  constructor
  · intro hcube
    rcases hsign with rfl | rfl
    · exact port_eq_coordinate_of_sum_cube_eq_one b hnorm hcube
    · have hnorm' : ∑ v, (- b v) ^ 2 = 1 := by
        simpa only [neg_pow, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] using hnorm
      have hcube' : ∑ v, (- b v) ^ 3 = 1 := by
        simp only [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul,
          Finset.sum_neg_distrib, hcube, neg_neg]
      obtain ⟨r, hr⟩ := port_eq_coordinate_of_sum_cube_eq_one (fun v => -b v) hnorm' hcube'
      refine ⟨r, fun v => ?_⟩
      by_cases hv : v = r <;> simpa [hv] using congrArg Neg.neg (hr v)
  · rintro ⟨r, hr⟩
    calc
      ∑ v, b v ^ 3 = b r ^ 3 := by
        apply Finset.sum_eq_single r
        · intro v _ hv
          simp [hr v, hv]
        · simp
      _ = σ := by
        rcases hsign with h | h <;> norm_num [hr r, h]

end C145.Pulse
