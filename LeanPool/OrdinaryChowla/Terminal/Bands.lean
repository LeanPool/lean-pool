/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.PrimeRange
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prime counts and interval scales in the terminal comparison -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.dyadic (D : Scene) : D.U = PrimeTwist.dyadicPrimes D.Q := by
  unfold Scene.U Law.primes PrimeTwist.dyadicPrimes
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul, Nat.ceil_natCast, Nat.ceil_natCast]

theorem Q_tendsto (hb : 0 < b) :
    Tendsto (fun D => (D.Q : ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((rate_lt_Q hb 1).mono fun _ h => h.le) (rate_tendsto one_pos)

theorem Q_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q : ℝ) ^ K ≤ D.Y := by
  filter_upwards [window, height_power K] with D hw hh
  exact (pow_le_pow_left₀ (by positivity) hw.1.Qh _).trans hh

theorem Y_tendsto (hb : 0 < b) : Tendsto Scene.Y (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((Q_power 1).mono fun _ h => by simpa using h) (Q_tendsto hb)

theorem Q_five_rate (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q : ℝ) ^ 5 * rate D.x k ≤ D.h := by
  filter_upwards [window, rate_lt_Q hb k] with D hw h
  refine (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (D.Q : ℝ) ^ 5)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (by linarith [hw.1.Q_two]) (by decide : 5 + 1 ≤ 20)).trans
    hw.1.long

theorem Scene.Window.Y_le (hw : D.Window a b B C) : D.Y ≤ D.x := by
  have hh : 1 ≤ (D.h : ℝ) := Nat.one_le_cast.mpr hw.h_pos
  have hx := hw.large
  have h₁ : (D.X : ℝ) ≤ 2 * D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D.x by linarith)]
  apply (div_le_iff₀ (show 0 < (100 : ℝ) * D.h by linarith)).mpr
  exact h₁.trans (by nlinarith)

theorem logY_power_Q (K : ℕ) (hb : (K : ℝ) ≤ b) :
    ∀ᶠ D in scenes a b B C j, (log D.Y) ^ K ≤ D.Q := by
  filter_upwards [window, scene_scale] with D hw hs
  have h₁ : 0 ≤ log D.Y := log_nonneg (hs.one.trans hs.small)
  have h₂ : log D.Y ≤ log D.x := log_le_log hs.ypos hw.1.Y_le
  refine (pow_le_pow_left₀ h₁ h₂ K).trans ?_
  rw [← Real.exp_log (Real.log_pos hw.1.large), ← Real.exp_natCast_mul,
    ← Real.exp_log hw.1.Q_pos]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hb
    (zero_le_one.trans hw.1.scale)).trans hw.1.lowerQ)

theorem rate_card (hb : 0 < b) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ D in scenes a b B C j, rate D.x k ≤ (D.U.card : ℝ) ^ t := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / t)
  filter_upwards [window, rate_pow_card hb k K] with D hw hk
  calc
    _ = rate D.x k ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ rate D.x k ^ ((K : ℝ) * t) :=
      rpow_le_rpow_of_exponent_le (rate_ge_one hw.1.scale k) ((div_lt_iff₀ ht).mp hK).le
    _ = (rate D.x k ^ K) ^ t := by rw [Real.rpow_mul (rate_pos ..).le, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (rate_pos ..).le _) hk ht.le

end Chowla.Terminal
