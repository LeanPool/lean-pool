/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution

/-! # Stefan front: admissible regimes and scaling

Regime boundaries are proved, not assumed:
positive latent heat advances, pins, or retreats
by the sign of delivered heat; zero latent heat
is degenerate with no balance solution under
nonzero heat and every advance a solution under
zero heat; melt-through inside the specimen
exists exactly in the advancing regime from
below H. Scaling laws are exact. Candidate only,
declared inputs only, no added numbers.
-/

namespace LeanPool.StefanFrontInterface

public section

theorem zero_latent_no_solution {q x : Rat} (hq : q ≠ 0) :
    ¬ ((0 : Rat) * x = q) := by grind

theorem zero_latent_all_solutions {x : Rat} :
    (0 : Rat) * x = 0 := by grind

theorem advance_sign_regime {L q : Rat} (hL : 0 < L) :
    (0 < stepWidth L q ↔ 0 < q)
      ∧ (stepWidth L q = 0 ↔ q = 0)
      ∧ (stepWidth L q < 0 ↔ q < 0) :=
  stepWidth_sign hL

theorem meltthrough_exists {L q H s0 : Rat} (hL : 0 < L)
    (hq : 0 < q) :
    ∃ n : Nat, H < frontAt L q s0 n := by
  obtain ⟨n, hn, -⟩ := front_cross hL hq
    (s0 := s0) (bound := H)
  exact ⟨n, hn⟩

theorem no_meltthrough_nonpos {L q H s0 : Rat}
    (hL : 0 < L) (hq : q ≤ 0) (hlt : s0 < H)
    (n : Nat) : frontAt L q s0 n < H := by
  rw [frontAt_closed]
  have hs : stepWidth L q ≤ 0 := by
    by_cases hq0 : q = 0
    · rw [(stepWidth_eq_zero (ne_zero_of_pos hL)).mpr hq0]
      grind
    · have hneg : stepWidth L q < 0 :=
        stepWidth_neg hL (by grind)
      grind
  have hmul := Rat.mul_nonneg (nat_cast_nonneg n)
    (show (0 : Rat) ≤ -stepWidth L q by grind)
  grind

theorem already_melted {H s0 : Rat} (h : H ≤ s0) :
    remaining H s0 ≤ 0 ∧ (0 < H → 1 ≤ meltFrac H s0) := by
  refine ⟨by unfold remaining; grind, fun hH => ?_⟩
  unfold meltFrac
  rw [le_div_iff_of_pos hH]
  grind

theorem critHeat_sign {L H s0 : Rat} (hL : 0 < L) :
    (0 < critHeat L H s0 ↔ s0 < H)
      ∧ (critHeat L H s0 = 0 ↔ s0 = H)
      ∧ (critHeat L H s0 < 0 ↔ H < s0) := by
  unfold critHeat
  refine ⟨⟨fun h => ?_, fun h =>
      Rat.mul_pos hL (by grind)⟩,
    ⟨fun h => by grind, fun h => by rw [h]; grind⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases hc : s0 < H
    · exact hc
    · have : L * (H - s0) ≤ 0 := by
        have hmul := Rat.mul_nonneg (show (0 : Rat) ≤ L by grind)
          (show (0 : Rat) ≤ s0 - H by grind)
        grind
      grind
  · by_cases hc : H < s0
    · exact hc
    · have : 0 ≤ L * (H - s0) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
  · have hmul := Rat.mul_pos hL
      (show (0 : Rat) < s0 - H by grind)
    grind

theorem scale_step_joint {L q c : Rat} (hc : c ≠ 0)
    (hL : L ≠ 0) :
    stepWidth (c * L) (c * q) = stepWidth L q := by
  unfold stepWidth; grind

theorem scale_step_q {L q c : Rat} :
    stepWidth L (c * q) = c * stepWidth L q := by
  unfold stepWidth; grind

theorem scale_step_L {L q c : Rat} (hc : c ≠ 0) :
    stepWidth (c * L) q = stepWidth L q / c := by
  unfold stepWidth; grind

theorem scale_frac_joint {H s c : Rat} (hc : c ≠ 0) :
    meltFrac (c * H) (c * s) = meltFrac H s := by
  unfold meltFrac; grind

theorem scale_remaining {H s c : Rat} :
    remaining (c * H) (c * s) = c * remaining H s := by
  unfold remaining; grind

theorem scale_critHeat {L H s0 c : Rat} :
    critHeat (c * L) H s0 = c * critHeat L H s0 := by
  unfold critHeat; grind

theorem scale_front_joint {L q s0 c : Rat} (hc : c ≠ 0)
    (hL : L ≠ 0) (n : Nat) :
    frontAt (c * L) (c * q) s0 n = frontAt L q s0 n := by
  rw [frontAt_closed, frontAt_closed,
    scale_step_joint hc hL]

theorem half_latent_double_step {L q : Rat} (hL : L ≠ 0) :
    stepWidth (L / 2) q = 2 * stepWidth L q := by
  unfold stepWidth; grind

theorem double_latent_half_step {L q : Rat} :
    stepWidth (2 * L) q = stepWidth L q / 2 := by
  unfold stepWidth; grind

-- @main
theorem admissible_regimes {L q H s0 x : Rat}
    (hL : 0 < L) (hH : 0 < H) (hlt : s0 < H) :
    (0 < stepWidth L q ↔ 0 < q)
      ∧ (stepWidth L q = 0 ↔ q = 0)
      ∧ (stepWidth L q < 0 ↔ q < 0)
      ∧ (q ≠ 0 → ¬ ((0 : Rat) * x = q))
      ∧ ((0 : Rat) * x = 0)
      ∧ (0 < q → ∃ n : Nat, H < frontAt L q s0 n)
      ∧ (q ≤ 0 → ∀ n : Nat, frontAt L q s0 n < H)
      ∧ (0 < critHeat L H s0)
      ∧ (H ≤ s0 → remaining H s0 ≤ 0
        ∧ 1 ≤ meltFrac H s0) := by
  obtain ⟨a1, a2, a3⟩ := stepWidth_sign hL
  exact ⟨a1, a2, a3,
    fun h => zero_latent_no_solution h,
    zero_latent_all_solutions,
    fun h => meltthrough_exists hL h,
    fun h n => no_meltthrough_nonpos hL h hlt n,
    critHeat_pos hL hlt,
    fun h => ⟨(already_melted h).1,
      (already_melted h).2 hH⟩⟩

-- @main
theorem scaling_regimes {L q H s0 c : Rat} (hc : c ≠ 0)
    (hL : L ≠ 0) :
    stepWidth (c * L) (c * q) = stepWidth L q
      ∧ stepWidth L (c * q) = c * stepWidth L q
      ∧ stepWidth (c * L) q = stepWidth L q / c
      ∧ meltFrac (c * H) (c * s0) = meltFrac H s0
      ∧ remaining (c * H) (c * s0)
        = c * remaining H s0
      ∧ critHeat (c * L) H s0 = c * critHeat L H s0
      ∧ (∀ n : Nat, frontAt (c * L) (c * q) s0 n
        = frontAt L q s0 n)
      ∧ stepWidth (L / 2) q = 2 * stepWidth L q
      ∧ stepWidth (2 * L) q = stepWidth L q / 2 := by
  exact ⟨scale_step_joint hc hL, scale_step_q,
    scale_step_L hc, scale_frac_joint hc,
    scale_remaining, scale_critHeat,
    fun n => scale_front_joint hc hL n,
    half_latent_double_step hL,
    double_latent_half_step⟩
