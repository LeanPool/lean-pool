/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Transport
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Packing bounds for separated and reciprocal positions -/

@[expose] public section

namespace Chowla.Lift

open Finset
variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q B : ℝ} {X v : α → ℝ}

/-- At most 1+L separated points lie in an interval of diameter L. -/
theorem separated_count (S : Finset α) (X : α → ℝ)
    (hsep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |X x - X y| ≤ B) : (S.card : ℝ) ≤ B + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  obtain ⟨x, hx, hmin⟩ := exists_min_image S X hs
  let index := fun y => ⌊X y - X x⌋₊
  have hin : Set.MapsTo index (S : Set α) (range (⌊B⌋₊ + 1) : Set ℕ) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono ((abs_le.mp (hdiam _ hy _ hx)).2)))
  have inj : Set.InjOn index (S : Set α) := by
    intro y hy z hz hidx
    by_contra hne
    have hy1 := Nat.floor_le (sub_nonneg.mpr (hmin y hy))
    have hz1 := Nat.floor_le (sub_nonneg.mpr (hmin z hz))
    have hy2 := Nat.lt_floor_add_one (X y - X x)
    have hz2 := Nat.lt_floor_add_one (X z - X x)
    dsimp [index] at hidx
    rw [hidx] at hy1 hy2
    exact (hsep y z hne).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h := card_le_card_of_injOn _ hin inj
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [Nat.floor_le hB])

theorem Positions.card_bound (h : Positions E X P Y Q) (S : Finset α) :
    (S.card : ℝ) ≤ 2 * Y := by
  apply (separated_count S X h.sep h.ypos.le _).trans (by linarith [h.hY])
  intro x _ y _
  rw [abs_sub_le_iff]
  constructor <;> linarith [(h.scale x).1, (h.scale x).2, (h.scale y).1, (h.scale y).2]

theorem Positions.unit_bound (h : Positions E X P Y Q) (S : Finset α) (z : ℝ) :
    ((S.filter fun x => z ≤ X x ∧ X x ≤ z + 1).card : ℝ) ≤ 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  apply separated_count _ X h.sep zero_le_one
  intro x hx y hy
  obtain ⟨_, h1, h2⟩ := mem_filter.mp hx
  obtain ⟨_, h3, h4⟩ := mem_filter.mp hy
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem Positions.inverse_dist (h : Positions E X P Y Q) (x y : α) :
    |X x - X y| ≤ 4 * |Y ^ 2 / X x - Y ^ 2 / X y| := by
  have hx := h.xpos x
  have hy := h.xpos y
  have hY := h.ypos
  have eq : Y ^ 2 / X x - Y ^ 2 / X y = Y ^ 2 / (X x * X y) * (X y - X x) := by
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < Y ^ 2 / (X x * X y)),
    abs_sub_comm (X y), ← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [← mul_div_assoc, one_le_div (by positivity)]
  exact (mul_le_mul (h.scale x).2 (h.scale y).2 hy.le (by positivity)).trans
    (le_of_eq (by ring))

theorem Positions.inverse_unit_bound (h : Positions E X P Y Q)
    (S : Finset α) (hB : 0 ≤ B) (hv : ∀ x ∈ S, |v x - Y ^ 2 / X x| ≤ B) (z : ℝ) :
    ((S.filter fun x => z ≤ v x ∧ v x ≤ z + 1).card : ℝ) ≤ 4 * (2 * B + 1) + 1 := by
  apply separated_count _ X h.sep (by positivity)
  intro x hx y hy
  obtain ⟨hx, h1, h2⟩ := mem_filter.mp hx
  obtain ⟨hy, h3, h4⟩ := mem_filter.mp hy
  apply (h.inverse_dist x y).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨hx1, hx2⟩ := abs_sub_le_iff.mp (hv x hx)
  obtain ⟨hy1, hy2⟩ := abs_sub_le_iff.mp (hv y hy)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Chowla.Lift
