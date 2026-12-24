/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerDefs
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Sqrt Mix Grid -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset
namespace Mixer

/-- The failure indicator for a real parameter and a natural multiplier. -/
def bad (r x : ℝ) (h : ℕ) : ℝ :=
  if r < Int.fract ((h : ℝ) * x) ∧ Int.fract ((h : ℝ) * x) < 1 - r then 1 else 0

theorem bad_le (r x : ℝ) (h : ℕ) : bad r x h ≤ 1 := by
  unfold bad
  split <;> norm_num

theorem bad_near {r x : ℝ} {h : ℕ} {k : ℤ} (hk : |(h : ℝ) * x - k| ≤ r) :
    bad r x h = 0 := by
  refine ite_eq_right ?_
  intro hc
  rcases abs_le.mp hk with ⟨hl, hu⟩
  rcases le_or_gt k ⌊(h : ℝ) * x⌋ with h₁|h₁
  · have : (k : ℝ) ≤ (⌊(h : ℝ) * x⌋:ℝ) := by exact_mod_cast h₁
    unfold Int.fract at hc
    linarith
  · have : (⌊(h : ℝ) * x⌋:ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊(h : ℝ) * x⌋+1 ≤ k by omega)
    unfold Int.fract at hc
    linarith

private theorem integer_span (S : Finset ℕ) (f : ℕ → ℤ) (a b : ℝ)
    (hab : a ≤ b) (hs : ∀ j ∈ S, a < f j ∧ (f j : ℝ) < b)
    (hi : Set.InjOn f (S : Set ℕ)) :
    (S.card : ℝ) ≤ b - a + 1 := by
  have h : S.card ≤ (Icc (⌊a⌋+1) ⌊b⌋).card := by
    apply card_le_card_of_injOn f _ hi
    intro j hj
    rcases hs j hj with ⟨h₁, h₂⟩
    exact mem_Icc.mpr ⟨Int.floor_lt.mpr h₁, Int.le_floor.mpr h₂.le⟩
  rw [Int.card_Icc, show ⌊b⌋+1 - (⌊a⌋+1)=⌊b⌋-⌊a⌋ by ring] at h
  have hh : (S.card : ℤ) ≤ ⌊b⌋-⌊a⌋ := by
    have := Int.floor_mono hab
    omega
  have h' : (S.card : ℝ) ≤ (⌊b⌋:ℝ) - (⌊a⌋:ℝ) := by exact_mod_cast hh
  linarith [Int.floor_le b, Int.lt_floor_add_one a]

/-- Count one block of a rational rotation with small phase drift. -/
theorem block {r x e : ℝ} {s : ℕ} {a : ℤ}
    (hs : 0 < s) (hr : r ≤ 1 / 2) (he : 0 ≤ e)
    (hc : IsCoprime (s : ℤ) a) (ha : |(s : ℝ) * x - a| ≤ e) (b : ℕ) :
    (∑ j ∈ range s, bad r x (b + j + 1)) ≤ (s : ℝ) * (1 - 2 * r + 2 * e) + 1 := by
  let R := (s : ℝ) * x - a
  let f (j : ℕ) : ℤ := a * (↑(b + j + 1: ℕ)) - (s : ℤ)*⌊(↑(b + j + 1: ℕ): ℝ) * x⌋
  let S := (range s).filter (fun j => r < Int.fract ((↑(b + j + 1: ℕ): ℝ) * x) ∧
      Int.fract ((↑(b + j + 1: ℕ): ℝ) * x) < 1 - r)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hg : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < s := mem_range.mp (mem_filter.mp hi).1
    have hj' : j < s := mem_range.mp (mem_filter.mp hj).1
    have hd : (s : ℤ) ∣ a * ((i : ℤ) - j) := by
      refine ⟨⌊(↑(b + i + 1: ℕ): ℝ) * x⌋ - ⌊(↑(b + j + 1: ℕ): ℝ) * x⌋, ?_⟩
      unfold f at heq
      simp only [Nat.cast_add, Nat.cast_one] at *
      linarith only [heq]
    have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (hc.dvd_of_dvd_mul_left hd) (by omega)
    omega
  have hspan : ∀ j ∈ S, (s : ℝ) * (r - e) - b * R < (f j: ℝ) ∧
      (f j: ℝ) < (s : ℝ) * (1 - r + e) - b * R := by
    intro j hj
    obtain ⟨hj', hj1, hj2⟩ := mem_filter.mp hj
    have hjs : (j : ℝ) + 1 ≤ s := by exact_mod_cast (mem_range.mp hj')
    have hje : |((j : ℝ) + 1) * R| ≤ (s : ℝ) * e := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity)]
      exact mul_le_mul hjs ha (abs_nonneg _) hs'.le
    have hid : (f j: ℝ) = (s : ℝ) * Int.fract ((↑(b + j + 1: ℕ): ℝ) * x) -
        (b : ℝ) * R - ((j : ℝ) + 1) * R := by
      unfold f R Int.fract
      push_cast
      ring
    rw [hid]
    have h1 := mul_lt_mul_of_pos_left hj1 hs'
    have h2 := mul_lt_mul_of_pos_left hj2 hs'
    constructor <;> linarith only [h1, h2, (abs_le.mp hje).1, (abs_le.mp hje).2]
  have hbound := integer_span S f _ _
    (sub_le_sub (mul_le_mul_of_nonneg_left (show r - e ≤ 1 - r + e by linarith) hs'.le)
      (le_refl ((b : ℝ) * R))) hspan hg
  have hsum : (∑ j ∈ range s, bad r x (b + j + 1)) = (S.card : ℝ) := by
    simp only [bad, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hsum]
  linarith only [hbound]

end Mixer
end Twist.RootGap
