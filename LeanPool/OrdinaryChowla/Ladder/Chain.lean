/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Stage

/-! # Propagating a correlation along an arbitrary finite route

The radius at each step reserves room for all remaining changes.
The center at H is exactly 2 X H / H₀.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic

/-- Double logarithm of the ambient scale. -/
def R (X : ℝ) := Real.log (Real.log X)
/-- Integer height obtained by raising the double logarithm to the twelfth power. -/
def height (X : ℝ) := ⌈(R X) ^ 12⌉₊
/-- Ambient scale rescaled in proportion to the interval length. -/
def Y (X : ℝ) (H₀ H : ℕ) := 2 * X / H₀ * H
/-- Remaining margin after the quadratic loss in `δ`. -/
def room (δ : ℝ) := 2 - 200000 * δ ^ 2

variable {W : Waves} {A B : Finset ℕ} {X c δ δ' : ℝ} {H₀ H T M ℓ : ℕ}

theorem room_start (h : Small δ) : 1 ≤ room δ := by
  unfold room
  linarith [h.square_small]

theorem room_max (δ : ℝ) : room δ ≤ 2 := sub_le_self _ (by positivity)

theorem room_next (hd : 0 < δ') (h : δ' ≤ δ / 2) :
    target (room δ) δ ≤ room δ' := by
  have hs := pow_le_pow_left₀ hd.le h 2
  unfold target room
  linarith [sq_nonneg δ]

theorem best_mono (W : Waves) (f : Word) (H : ℕ) (hx : 0 < X) (hh : 0 < H)
    {r s : ℝ} (he : r ≤ s) : best W f X H r ≤ best W f X H s :=
  best_le fun _ ha hk => ip_le_best hh (ha.mono hx he) hk

theorem Y_first (X : ℝ) (h₀ : 0 < H₀) : Y X H₀ H₀ = 2 * X := by
  unfold Y
  field_simp

theorem Y_next (X : ℝ) (H₀ H ℓ : ℕ) : Y X H₀ (2 ^ ℓ * H) = (2 : ℝ) ^ ℓ * Y X H₀ H := by
  unfold Y
  push_cast
  ring

theorem Y_lower (hx : 0 < X) (h₀ : 0 < H₀) (hh : H₀ ≤ H) : 2 * X ≤ Y X H₀ H := by
  calc
    _ = Y X H₀ H₀ := (Y_first X h₀).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)

theorem Y_upper (hx : 0 < X) (h₀ : 0 < H₀) (hh : H ≤ T) : Y X H₀ H ≤ 2 * X * T := by
  unfold Y
  exact mul_le_mul (div_le_self (by positivity) (by exact_mod_cast h₀))
    (Nat.cast_le.mpr hh) (by positivity) (by positivity)

theorem R_mono {Z : ℝ} (hx : 1 < X) (hz : X ≤ Z) : R X ≤ R Z :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hz)

/-- Large-base inequalities required simultaneously along the route. -/
structure Base (X : ℝ) (T : ℕ) : Prop where
  gt : 1 < X
  pos : 0 < R X
  upper : (T : ℝ) ≤ 2 * (R X) ^ 12
  short : 64 * (T : ℝ) ≤ X
  log_size : (T : ℝ) ≤ Real.log X
  fence_le : fence T ≤ R X / 2

/-- Only the two analytic estimates needed below the last length. -/
def Early (W : Waves) (c : ℝ) (M : ℕ) : Prop :=
  ∀ H : ℕ, M ≤ H → ∀ Z : ℝ, 1 < Z → 0 < R Z → 64 * (H : ℝ) ≤ Z →
    (H : ℝ) ≤ 2 * (R Z) ^ 12 → ∀ ℓ : ℕ, Gap H ℓ →
    Selector W Z H ℓ (threshold c H) ∧ RaiseAt W Z H (threshold c H)

/-- Length beyond which the ladder estimates and the initial bound are available. -/
structure Cutoff (W : Waves) (c : ℝ) (M : ℕ) : Prop where
  usable : ∀ H ≥ M, Usable c H
  early : Early W c M

theorem Base.comparisons (b : Base X T) (h₀ : 0 < H₀) (hh : H₀ ≤ H) (ht : H ≤ T) :
    1 < Y X H₀ H ∧ 0 < R (Y X H₀ H) ∧ 64 * (H : ℝ) ≤ Y X H₀ H ∧
      (H : ℝ) ≤ 2 * (R (Y X H₀ H)) ^ 12 ∧ fence T ≤ R (Y X H₀ H) / 2 := by
  have hx := b.gt
  have hx' : 0 < X := by linarith
  have hlow : X ≤ Y X H₀ H := le_trans (by linarith) (Y_lower hx' h₀ hh)
  have hr := R_mono hx hlow
  have hT : (H : ℝ) ≤ T := by exact_mod_cast ht
  have h₁ := (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 64)).trans b.short
  exact ⟨hx.trans_le hlow, b.pos.trans_le hr, h₁.trans hlow,
    (hT.trans b.upper).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ b.pos.le hr 12) (by norm_num)), b.fence_le.trans (by linarith)⟩

theorem propagate (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2 * X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H (room (threshold c H)) := by
  have h₀ := (d.usable H₀ hM).pos
  induction route with
  | start =>
    rw [Y_first X h₀]
    have hx : 0 < X := lt_trans zero_lt_one b.gt
    exact hstart.trans (best_mono W _ H₀ (by positivity) h₀
      (room_start (d.usable H₀ hM).ready.small))
  | @extend H ℓ p g ih =>
    have hH : H ≤ 2 ^ ℓ * H := Nat.le_mul_of_pos_left _ (by positivity)
    have ht' := hH.trans ht
    have hu := d.usable H (hM.trans p.mono)
    have hu' := d.usable _ (hM.trans (p.mono.trans hH))
    obtain ⟨hz, hr, hy, hr', hf⟩ := b.comparisons h₀ p.mono ht'
    obtain ⟨sel, raise⟩ := d.early H (hM.trans p.mono) _ hz hr hy hr' ℓ g
    have he := one_change e hu ht' g hz hf sel raise
      (room_start hu.ready.small) (room_max _) (ih ht')
    rw [Y_next]
    have hz' := lt_trans zero_lt_one hz
    exact he.trans (best_mono W _ _ (by positivity) hu'.pos
      (room_next hu'.ready.small.pos (hu.ready.half g.lower)))

theorem reach_last (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2 * X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H 2 := by
  have h₀ := (d.usable H₀ hM).pos
  have hy := (b.comparisons h₀ route.mono ht).1
  exact (propagate route ht b d hM e hstart).trans
    (best_mono W _ H (lt_trans zero_lt_one hy) (h₀.trans_le route.mono) (room_max _))

end Chowla.Ladder
