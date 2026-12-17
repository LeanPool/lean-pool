/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedGraph.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Prime counts and inner sliding lengths -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.PQ (w : D.Window a b B C) (hb : 2 ≤ b) :
    2 * D.P ≤ D.Q := by
  have hp : 2 ≤ (D.P : ℝ) := by exact_mod_cast w.posP
  have hpp : 0 < (D.P : ℝ) := by linarith
  have hle : (D.P : ℝ) ^ 2 ≤ D.Q := by
    apply (Real.log_le_log_iff (by positivity) w.Q_pos).mp
    rw [Real.log_pow]
    push_cast
    linarith only [w.upperP, w.lowerQ, mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x from zero_le_one.trans w.scale)]
  have hle' : 2 * (D.P : ℝ) ≤ D.Q := by nlinarith only [hle, hp]
  exact_mod_cast hle'

theorem Scene.Window.card_bound (w : D.Window a b B C) :
    (D.Q : ℝ) ≤ D.U.card * (R D.x) ^ 5 := by
  have hq := w.Q_pos
  have hr := zero_lt_one.trans_le w.scale
  have hu : 1 / (R D.x) ^ 5 ≤ (D.U.card : ℝ) / D.Q := by
    refine w.massQ.trans ?_
    calc
      _ ≤ ∑ _p ∈ D.U, 1 / (D.Q : ℝ) :=
        sum_le_sum fun p hp => one_div_le_one_div_of_le hq
          (by exact_mod_cast (Law.mem_primes.mp hp).1.1)
      _ = _ := by rw [sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hq, one_mul] at hu
  exact hu

theorem Scene.Window.graph_primes (w : D.Window a b B C) (hb : 2 ≤ b) :
    MarkedGraph.Primes D.S D.U D.Q := by
  have hc : 0 < (D.U.card : ℝ) * (R D.x) ^ 5 := w.Q_pos.trans_le w.card_bound
  have hr := zero_lt_one.trans_le w.scale
  refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,
    fun p hp => (Law.mem_primes.mp hp).2, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro p hp hq
    exact ((Law.mem_primes.mp (w.primes hp)).1.2.not_ge)
      ((w.PQ hb).trans (Law.mem_primes.mp hq).1.1)
  · intro p hp
    obtain ⟨⟨hl, hu⟩, _⟩ := Law.mem_primes.mp hp
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu.le⟩
  · exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hc (by positivity)))

theorem Scene.Window.step_ge (w : D.Window a b B C) (hb : 2 ≤ b) :
    (D.P : ℝ) ≤ step D.h D.Q := by
  have hPQ := w.PQ hb
  have hPQ' : (D.P : ℝ) ≤ D.Q := by exact_mod_cast (show D.P ≤ D.Q by omega)
  suffices D.Q ≤ step D.h D.Q by exact_mod_cast (show D.P ≤ step D.h D.Q by omega)
  apply Nat.le_floor
  apply (le_div_iff₀ (by have := w.Q_pos; positivity)).mpr
  have ht : 8 ≤ (D.Q : ℝ) ^ 18 :=
    le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 18) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  calc
    _ = 8 * (D.Q : ℝ) ^ 2 := by ring
    _ ≤ (D.Q : ℝ) ^ 18 * (D.Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = (D.Q : ℝ) ^ 20 := by ring
    _ ≤ _ := w.long

theorem scene_step : ∀ᶠ D in scenes a b B C j, (step D.h D.Q : ℝ) ≤ exp (log D.h) := by
  filter_upwards [window, scene_scale] with D hw hs
  rw [Real.exp_log (Nat.cast_pos.mpr hw.1.h_pos)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ 8 * (D.Q : ℝ) by
    linarith only [hw.1.Q_two])).trans hs.step_le

theorem rate_pow_card (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (rate D.x l) ^ K ≤ D.U.card := by
  filter_upwards [window, rate_pow_Q hb (max l 1) (K + 5),
    log_rad_tendsto.eventually_ge_atTop 1] with D hw hq hr
  have hp := zero_lt_one.trans_le hw.1.scale
  have h₁ := rate_mono hr (le_max_left l 1)
  have h₂ := rate_mono hr (le_max_right l 1)
  rw [rate_one hp] at h₂
  refine le_of_mul_le_mul_right (le_trans ?_ (hq.trans hw.1.card_bound)) (by positivity)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (rate_pos ..).le h₁ _) (pow_le_pow_left₀ hp.le h₂ _)
    (by positivity) (pow_nonneg (rate_pos ..).le _)
end Chowla.Terminal
