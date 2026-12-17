/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Limits
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scales for the terminal graph -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.Window.Q_two (w : D.Window a b B C) : 2 ≤ (D.Q : ℝ) := by
  exact_mod_cast w.posQ

theorem Scene.Window.Q_pos (w : D.Window a b B C) : 0 < (D.Q : ℝ) := by linarith [w.Q_two]

theorem Scene.Window.long (w : D.Window a b B C) : (D.Q : ℝ) ^ 20 ≤ D.h := by
  exact_mod_cast w.length

theorem Scene.Window.h_pos (w : D.Window a b B C) : 0 < D.h :=
  (pow_pos (zero_lt_two.trans_le w.posQ) 20).trans_le w.length

theorem Scene.Window.Qh (w : D.Window a b B C) : (D.Q : ℝ) ≤ D.h :=
  (le_self_pow₀ (show 1 ≤ (D.Q : ℝ) by linarith only [w.Q_two])
    (by decide : 20 ≠ 0)).trans w.long

theorem scene_long :
    ∀ᶠ D in scenes a b B C j, (D.Q : ℝ) ^ 20 ≤ D.h :=
  window.mono fun _ hw => hw.1.long

/-- The terminal height dominates every fixed power of the length,
even when the upper exponent C depends on the number of slots. -/
theorem height_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.h : ℝ) ^ K ≤ D.Y := by
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp
    (rad_tendsto (a:=a) (b:=b) (B:=B) (C:=C) (j:=j))
  filter_upwards [window, ht.eventually_ge_atTop (100 + ((K : ℝ) + 1) * C)] with D hw hl
  have w := hw.1
  have hR := w.scale
  change 100 + ((K : ℝ) + 1) * C ≤ exp (R D.x) / (R D.x) ^ 1 at hl
  rw [pow_one, le_div_iff₀ (zero_lt_one.trans_le hR),
    show exp (R D.x) = log D.x from Real.exp_log (Real.log_pos w.large)] at hl
  have hh : 0 < (D.h : ℝ) := Nat.cast_pos.mpr w.h_pos
  apply (le_div_iff₀ (show 0 < 100 * (D.h : ℝ) by positivity)).mpr
  refine le_trans ?_ (Nat.le_ceil D.x)
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans w.large)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hh.ne']
  linarith only [hR, hl, Real.log_le_self (show 0 ≤ (100 : ℝ) by norm_num),
    mul_le_mul_of_nonneg_left w.upper (show 0 ≤ (K : ℝ) + 1 by positivity)]

theorem rate_lt_Q (hb : 0 < b) (l : ℕ) :
    ∀ᶠ D in scenes a b B C j, rate D.x l < D.Q := by
  filter_upwards [window, large_x.eventually (rate_lt_exp l hb)] with D hw hl
  exact hl.trans_le ((Real.exp_le_exp.mpr hw.1.lowerQ).trans_eq
    (Real.exp_log hw.1.Q_pos))

theorem rate_pow_Q (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (rate D.x l) ^ K ≤ D.Q := by
  filter_upwards [rate_lt_Q hb (l + 1), log_rad_tendsto.eventually_ge_atTop (K : ℝ)]
    with D hl hk
  exact (rate_nat_pow hk ((Nat.cast_nonneg _).trans hk) l).trans hl.le

theorem scene_scale :
    ∀ᶠ D in scenes a b B C j, MarkedGraph.Scale D.X D.h D.Q := by
  filter_upwards [window, height_power 1] with D hw hy
  have w := hw.1
  rw [pow_one] at hy
  have hq : 1 ≤ (D.Q : ℝ) := by linarith only [w.Q_two]
  refine ⟨w.h_pos, hq, ?_, w.Qh.trans hy⟩
  have hh : 8 ≤ (D.Q : ℝ) ^ 19 :=
    le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 19) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  exact (mul_le_mul_of_nonneg_right hh w.Q_pos.le).trans ((pow_succ _ 19).symm.le.trans w.long)

end Chowla.Terminal
