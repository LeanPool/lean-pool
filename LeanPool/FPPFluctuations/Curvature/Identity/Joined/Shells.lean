/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Dyadic intervals and their test levels in the joining lemma (pl:3592–3625). -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem joined_forward_shell_mem {K j : ℕ} (hj : j < K) :
    ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1)) ∈ shellIntervals K := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

private theorem joined_reflect_shell_mem {K : ℕ} {a b : ℤ}
    (h : (a, b) ∈ shellIntervals K) : (-b, -a) ∈ shellIntervals K := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at h ⊢
  rcases h with ((h | h) | ⟨j, hj, h⟩) | ⟨j, hj, h⟩ <;>
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
  · exact Or.inl (Or.inl (Or.inr (by norm_num)))
  · exact Or.inl (Or.inl (Or.inl (by norm_num)))
  · exact Or.inr ⟨j, hj, rfl⟩
  · exact Or.inl (Or.inr ⟨j, hj, by simp only [neg_neg]⟩)

private theorem joined_forward_shell_cover {K : ℕ} {i : ℤ} (hi : 0 ≤ i)
    (hiK : i < (2 : ℤ) ^ K) :
    ∃ a b : ℤ, (a, b) ∈ shellIntervals K ∧ a ≤ i ∧ i < b := by
  by_cases hz : i = 0
  · subst i
    exact ⟨0, 1, by simp [shellIntervals], le_rfl, zero_lt_one⟩
  let n := i.toNat
  have hn : (n : ℤ) = i := Int.toNat_of_nonneg hi
  have hn0 : n ≠ 0 := by omega
  let j := Nat.log 2 n
  have hlo : (2 : ℕ) ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < (2 : ℕ) ^ (j + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hlo' : (2 : ℤ) ^ j ≤ i := by
    rw [← hn]
    exact_mod_cast hlo
  have hhi' : i < (2 : ℤ) ^ (j + 1) := by
    rw [← hn]
    exact_mod_cast hhi
  have hj : j < K := by
    by_contra! h
    exact (not_le_of_gt hiK) ((pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) h).trans hlo')
  exact ⟨_, _, joined_forward_shell_mem hj, hlo', hhi'⟩

/-- Each layer in the covered interval belongs to one of the shells. -/
theorem joined_shell_cover {K : ℕ} {i : ℤ} (hlo : -(2 : ℤ) ^ K ≤ i) (hhi : i < (2 : ℤ) ^ K) :
    ∃ I ∈ shellIntervals K, I.1 ≤ i ∧ i < I.2 := by
  by_cases hi : 0 ≤ i
  · obtain ⟨a, b, hab, ha, hb⟩ := joined_forward_shell_cover hi hhi
    exact ⟨(a, b), hab, ha, hb⟩
  · obtain ⟨a, b, hab, ha, hb⟩ :=
      joined_forward_shell_cover (i := -i - 1) (by omega) (by omega : -i - 1 < (2 : ℤ) ^ K)
    exact ⟨(-b, -a), joined_reflect_shell_mem hab, by dsimp; omega, by dsimp; omega⟩

/-- In a radius window that reaches a shell, its full length is at most that radius. -/
theorem joined_shell_length_le_radius {L : ℕ} {s : ℝ} (hLs : (L : ℝ) ≤ s)
    {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K)
    (hlo : -(⌊s / L⌋₊ : ℤ) < I.2) (hhi : I.1 < (⌊s / L⌋₊ : ℤ)) :
    ((I.2 : ℝ) - I.1) * L ≤ s := by
  have hl (j : ℕ) (hj : (2 : ℤ) ^ j ≤ (⌊s / L⌋₊ : ℤ)) : (2 : ℝ) ^ j * L ≤ s := by
    by_cases hL : L = 0
    · simpa only [hL, Nat.cast_zero, mul_zero] using hLs
    have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    have hs : 0 ≤ s / L := div_nonneg ((Nat.cast_nonneg L).trans hLs) hLpos.le
    have hj' : (2 : ℝ) ^ j ≤ (⌊s / L⌋₊ : ℝ) := by exact_mod_cast hj
    exact (le_div_iff₀ hLpos).mp (hj'.trans (Nat.floor_le hs))
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · simpa only [Int.cast_one, Int.cast_zero, sub_zero, one_mul] using hLs
  · simpa only [Int.cast_neg, Int.cast_one, Int.cast_zero, sub_neg_eq_add, zero_add, one_mul] using
    hLs
  · push_cast
    rw [pow_succ, show (2 : ℝ) ^ j * 2 - 2 ^ j = 2 ^ j by ring]
    exact hl j hhi.le
  · push_cast
    rw [pow_succ, show -((2 : ℝ) ^ j) - -(2 ^ j * 2) = 2 ^ j by ring]
    exact hl j (by dsimp at hlo; omega)

/-- The positive scale ratios have the triangle inequality in multiplicative form. -/
theorem joined_chiRatio_le_mul {h s r : ℝ} (hh : 0 < h) (hs : 0 < s) (hr : 0 < r) :
    chiRatio h r ≤ chiRatio h s * chiRatio s r := by
  unfold chiRatio
  apply max_le
  · calc
      h / r = (h / s) * (s / r) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_left ..) (le_max_left ..) (by positivity)
        ((div_nonneg hh.le hs.le).trans (le_max_left ..))
  · calc
      r / h = (s / h) * (r / s) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity)
        ((div_nonneg hs.le hh.le).trans (le_max_right ..))

/-- The global shell bound transfers to the local level with its radius weight restored. -/
theorem joined_intervalZ_le_of_shellZ_le (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (N : ℝ)
    (c₁ uStar ε Cε lam : ℝ) (i₀ : ℤ) {r Z : ℝ} (ω : Config 1)
    (hL : (L : ℝ) ≤ N) (hLpos : 0 < L) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hz : shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z)
    {I : ℤ × ℤ} (hI : I ∈ shellIntervals (shellCount L N)) :
    intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω ≤
      ENNReal.ofReal (Z * chiRatio ((I.2 - I.1) * L) r ^ lam) := by
  let A := chiRatio ((I.2 - I.1) * L) r
  have hab := (freq_shellIntervals_length hL hI).1
  have hwidth : (0 : ℝ) < (I.2 - I.1) * L := by
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hab)) (by exact_mod_cast hLpos)
  have hA : 0 < A := (div_pos hwidth hr).trans_le (le_max_left _ _)
  have hweight := (Finset.le_sup (f := fun J : ℤ × ℤ =>
    intervalZ μ t h L (i₀ + J.1) (i₀ + J.2) c₁ uStar ε Cε ω *
      ENNReal.ofReal (chiRatio ((J.2 - J.1) * L) r ^ (-lam))) hI).trans hz
  change _ * ENNReal.ofReal (A ^ (-lam)) ≤ _ at hweight
  have hcancel : ENNReal.ofReal (A ^ (-lam)) * ENNReal.ofReal (A ^ lam) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _), ← Real.rpow_add hA,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul hZ]
  have h := mul_le_mul_of_nonneg_right hweight (bot_le : 0 ≤ ENNReal.ofReal (A ^ lam))
  rw [mul_assoc, hcancel, mul_one] at h
  exact h

end FPPCurvature
