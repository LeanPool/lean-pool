/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Short

/-! # Disjoint short prime bands inside one dyadic interval

The lower endpoints are even. Reserving gaps between consecutive
bands gives an integer construction with uniform cardinalities and a
fixed positive fraction of the reciprocal mass.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Number of slices needed at relative width `ξ`. -/
def slices (ξ : ℝ) := ⌈1 / ξ⌉₊
/-- Even spacing between consecutive slice starts at dyadic level `k`. -/
def pitch (k : ℕ) (ξ : ℝ) := 2 * ⌈ξ * (2 : ℝ) ^ k / 16⌉₊
/-- Left endpoint of the slice with index `j`. -/
def edge (k : ℕ) (ξ : ℝ) (j : ℕ) := 2 ^ k + j * pitch k ξ
/-- All slice starts at a given dyadic level. -/
def group (ξ : ℝ) (k : ℕ) := (range (slices ξ)).image (edge k ξ)
/-- Prime strip with width parameter reduced by a factor of thirty-two. -/
def narrow (ξ : ℝ) (x : ℕ) := strip x (ξ / 32)

variable {ξ : ℝ} {j k x y : ℕ}

theorem pow_upper (hξ : 0 ≤ ξ) (hu : ξ ≤ 1 / 2) : (2 : ℝ) ^ ξ ≤ 1 + 2 * ξ := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * ξ by positivity)
  have h₁ : ξ ≤ 1 - (1 + 2 * ξ)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp]
  exact (mul_le_of_le_one_left hξ hlog).trans (h₁.trans hb)

theorem slices_pos (hξ : 0 < ξ) : 0 < slices ξ := Nat.ceil_pos.mpr (by positivity)

theorem slices_le (hξ : 0 < ξ) (hu : ξ ≤ 1) : (slices ξ : ℝ) ≤ 2 / ξ := by
  unfold slices
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ξ)).le.trans ?_
  field_simp
  linarith

theorem slices_ge (hξ : 0 < ξ) : 1 ≤ (slices ξ : ℝ) * ξ :=
  (div_le_iff₀ hξ).mp (Nat.le_ceil _)

theorem pitch_ge (k : ℕ) (ξ : ℝ) : ξ * (2 : ℝ) ^ k / 8 ≤ pitch k ξ := by
  unfold pitch
  push_cast
  linarith [Nat.le_ceil (ξ * (2 : ℝ) ^ k / 16)]

/-- Conditions ensuring an admissible width and a sufficiently large dyadic scale. -/
structure Grid (k : ℕ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  le : ξ ≤ 1
  large : 16 ≤ ξ * (2 : ℝ) ^ k

namespace Grid

variable (g : Grid k ξ)
include g

theorem pitch_pos : 0 < pitch k ξ := by
  have hp : 0 < (pitch k ξ : ℝ) := by linarith [pitch_ge k ξ, g.large]
  exact_mod_cast hp

theorem pitch_le : (pitch k ξ : ℝ) ≤ ξ * (2 : ℝ) ^ k / 4 := by
  have hx := g.pos
  unfold pitch
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ * (2 : ℝ) ^ k / 16), g.large]

theorem total : slices ξ * pitch k ξ ≤ 2 ^ k := by
  have hx := g.pos
  have hh : (slices ξ : ℝ) * (pitch k ξ : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      _ ≤ 2 / ξ * (ξ * (2 : ℝ) ^ k / 4) :=
        mul_le_mul (slices_le g.pos g.le) g.pitch_le (by positivity) (by positivity)
      _ ≤ _ := by field_simp; linarith [show 0 < (2 : ℝ) ^ k by positivity]
  exact_mod_cast hh

theorem edge_inside (hj : j < slices ξ) :
    2 ^ k ≤ edge k ξ j ∧ edge k ξ j + pitch k ξ ≤ 2 ^ (k + 1) := by
  have hb := (Nat.mul_le_mul_right _ (show j + 1 ≤ slices ξ from hj)).trans g.total
  rw [Nat.add_mul, one_mul] at hb
  unfold edge
  rw [pow_succ]
  omega

theorem inside (hx : x ∈ group ξ k) : 2 ^ k ≤ x ∧ x < 2 ^ (k + 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have hb := g.edge_inside (mem_range.mp hj)
  exact ⟨hb.1, lt_of_lt_of_le (Nat.lt_add_of_pos_right g.pitch_pos) hb.2⟩

omit g in
theorem even (hk : 0 < k) (hx : x ∈ group ξ k) : Even x := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) hk.ne').add
    ((even_two_mul _).mul_left j)

theorem ends (hx : x ∈ group ξ k) :
    (x : ℝ) * (2 : ℝ) ^ (ξ / 32) ≤ x + (pitch k ξ : ℝ) := by
  have hx' : (x : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hu := (g.inside hx).2.le
    rw [pow_succ'] at hu
    exact_mod_cast hu
  calc
    _ ≤ x * (1 + 2 * (ξ / 32)) := mul_le_mul_of_nonneg_left
      (pow_upper (by linarith [g.pos]) (by linarith [g.le])) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hx' g.pos.le, pitch_ge k ξ]

theorem prime_inside (hx : x ∈ group ξ k) {p : ℕ} (hp : p ∈ narrow ξ x) :
    2 ^ k ≤ p ∧ p < 2 ^ (k + 1) := by
  obtain ⟨_, hl, hu⟩ := (mem_strip (by linarith [g.le] : ξ / 32 ≤ 1)).mp hp
  have hh : p < x + pitch k ξ := by exact_mod_cast hu.trans_le (g.ends hx)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have he := g.edge_inside (mem_range.mp hj)
  exact ⟨he.1.trans (by exact_mod_cast hl), hh.trans_le he.2⟩

theorem disjoint (hx : x ∈ group ξ k) (hy : y ∈ group ξ k) (hne : x ≠ y) :
    Disjoint (narrow ξ x) (narrow ξ y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (mem_strip (by linarith [g.le] : ξ / 32 ≤ 1)).mp hp
  have h₂ := (mem_strip (by linarith [g.le] : ξ / 32 ≤ 1)).mp hq
  have h₃ : p < x + pitch k ξ := by exact_mod_cast h₁.2.2.trans_le (g.ends hx)
  have h₄ : p < y + pitch k ξ := by exact_mod_cast h₂.2.2.trans_le (g.ends hy)
  have h₅ := (strip_dyadic _ _ _ hp).1
  have h₆ := (strip_dyadic _ _ _ hq).1
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have hneq : i ≠ j := fun he => hne (by rw [he])
  unfold edge at *
  rcases lt_or_gt_of_ne hneq with h|h
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show i + 1 ≤ j from h)
    rw [Nat.add_mul, one_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show j + 1 ≤ i from h)
    rw [Nat.add_mul, one_mul] at hb
    omega

theorem card : (group ξ k).card = slices ξ := by
  have h : Function.Injective (edge k ξ) := by
    intro i j he
    exact Nat.mul_right_cancel g.pitch_pos (Nat.add_left_cancel he)
  rw [group, card_image_of_injective _ h, card_range]

end Grid
end Chowla.Ladder
