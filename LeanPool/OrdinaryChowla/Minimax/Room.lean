/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Scale
public import LeanPool.OrdinaryChowla.Raising.Appendix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting the inverse theorem inside the permitted triple-logarithmic scale -/

@[expose] public section
noncomputable section
open Filter Real

namespace Chowla.Minimax
open Ladder (triple triple_tendsto)

variable {C H B : ℕ} {a c : ℝ}

/-- Exponential size of the required base interval is automatic in this range. -/
theorem triple_room : ∀ᶠ H : ℕ in atTop, 1 ≤ triple H ∧ exp (triple H) ≤ H := by
  have hlog : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [triple_tendsto.eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0] with H ht hh h
  refine ⟨ht, ?_⟩
  rw [triple, exp_log (show 0 < log (log H) from h)]
  exact (log_le_self (zero_le_one.trans hh)).trans (log_le_self (Nat.cast_nonneg H))

theorem base_square : ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
    (H : ℝ) ^ (1 / 20 : ℝ) ≤ log B → H ^ 2 ≤ B := by
  filter_upwards [eventually_gt_atTop 0,
    Ladder.log_smaller 2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 20)] with H hh h
  intro B hb hlo
  have he : (H : ℝ) ^ 2 ≤ (B : ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    exact h.trans hlo
  exact_mod_cast he

/-- An arbitrary fixed power of the original accuracy parameter fits with
an explicit reduction of the triple-logarithm exponent. -/
theorem power_room (hc : 0 < c) (hca : c * (2 * C) ≤ a) :
    ∀ᶠ H : ℕ in atTop, (triple H ^ c + C) ^ C ≤ triple H ^ a := by
  have ht : Tendsto (fun H : ℕ => triple H ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp triple_tendsto
  filter_upwards [triple_tendsto.eventually_ge_atTop 1, ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop 2] with H hH h₁ h₂
  have h₃ : 0 ≤ triple H := zero_le_one.trans hH
  have hu : triple H ^ c + C ≤ (triple H ^ c) ^ 2 := by
    have hn : 0 ≤ triple H ^ c := by positivity
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hn]
  refine (pow_le_pow_left₀ (by positivity) hu C).trans ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast h₃]
  push_cast
  exact rpow_le_rpow_of_exponent_le hH hca

theorem inverse_room (hC : 2 ≤ C) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t →
      ∀ᶠ H : ℕ in atTop, let q := (triple H ^ c + C) ^ C; q ≤ triple H ^ a₀ ∧ q ≤ triple H ^ a₁ ∧
        exp q ≤ H := by
  let a := min 1 (min a₀ a₁)
  have ha : 0 < a := lt_min zero_lt_one (lt_min ha₀ ha₁)
  have hc : 0 < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨a / (2 * C), by positivity, ?_⟩
  intro c hpos hu
  have hac : c * (2 * C) ≤ a := (le_div_iff₀ (by positivity)).mp hu
  filter_upwards [power_room hpos hac, triple_room] with H hq hh
  have hm {x : ℝ} (hx : a ≤ x) := hq.trans (rpow_le_rpow_of_exponent_le hh.1 hx)
  have ht := hm (show a ≤ 1 from min_le_left _ _)
  rw [rpow_one] at ht
  exact ⟨hm ((min_le_right _ _).trans (min_le_left _ _)),
    hm ((min_le_right _ _).trans (min_le_right _ _)), (exp_le_exp.mpr ht).trans hh.2⟩

end Chowla.Minimax
