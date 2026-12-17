/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Gram.Families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A simultaneous schedule for weighted removal

Fix any integer ratio B at least two. First choose a small fixed mesh.
The prime bands then grow with H and remain disjoint within each family.
Only the threshold for the harmonic centers depends on their periods.
-/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Slot B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (first B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (second B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (first B H (width δ) k) ((B : ℝ) * X) (B * H) (goal δ))
    (hd : Removes W (Wave.weighted H) (second B H (width δ) k) ((B : ℝ) * X) (B * H) (goal δ)) :
    Choice W B H X δ L (512 / width δ) (2 ^ k)
      (first B H (width δ) k) (second B H (width δ) k) := by
  have hM : 0 < 2 ^ k * B * H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Slot.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha, hb, hc, hd⟩

/-- Explicit constant for the comparison with the full dyadic band. -/
theorem schedule_explicit (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512 / width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A, ρ, hρ, hpar⟩ := eventually_parameters hθ hnet hB' hξ he
  obtain ⟨J, hJ⟩ := eventually_slot_sum hξ he
  filter_upwards [hpar, hJ, eventually_slots hθ hB' hξ hd.width_one J L A,
    eventually_gt_atTop 0] with H hp hsum hs hH
  obtain ⟨hwin, hpr, hr, hR⟩ := hp
  obtain ⟨hp, hq⟩ := paired_bands hB' hs
  obtain ⟨hl, hl'⟩ := paired_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ slots H J) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ slots H J, slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0 : ℝ)<10 ^ 6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B : ℝ) * X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  obtain ⟨k, hk, ha, hb, hc, hd⟩ := hsel _ hx
  exact ⟨_, _, _, choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

/-- Simultaneous choices after H, then the first center X, are large. -/
theorem schedule (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B) (hd : Small δ) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∃ (C : ℕ) (P Q : Finset ℕ), Choice W B H X δ L κ C P Q :=
  ⟨512 / width δ, div_pos (by norm_num) (pow_pos hd.pos _),
    schedule_explicit hθ hnet hB hd L⟩

end Chowla.Gram
