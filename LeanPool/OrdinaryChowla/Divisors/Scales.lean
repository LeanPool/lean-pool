/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scales -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

/-- Central slope for the number of prime factors. -/
def slope : ℝ := 1 / 100000
/-- Leading coefficient for the logarithmic size of the divisors. -/
def rate : ℝ := slope / 10

lemma rate_pos : 0 < rate := by norm_num [rate, slope]

/-- Integer scale growing exponentially in one tenth of `x`. -/
def order (x : ℝ) := ⌊exp (x / 10)⌋₊
/-- Lower endpoint of the range of admissible factor counts. -/
def lower (x γ : ℝ) := ⌊(slope - 2 * γ) * x⌋₊
/-- Upper endpoint of the range of admissible factor counts. -/
def upper (x γ : ℝ) := ⌈(slope + 2 * γ) * x⌉₊
/-- Lower bound on the divisor scale. -/
def bot (x γ : ℝ) := exp ((rate - γ) * x ^ 2)
/-- Upper bound on the divisor scale. -/
def top (x γ : ℝ) := exp ((rate + γ) * x ^ 2)

/-- Simultaneous size and decay estimates for choosing the divisor family. -/
structure Ready (D : ℕ) (γ δ x : ℝ) : Prop where
  Dpos : 0 < D
  gpos : 0 < γ
  gsmall : γ < rate
  dpos : 0 < δ
  xbig : 200000 ≤ x
  dx : (16 : ℝ) * D ≤ x
  gx : 100 ≤ γ * x
  lg : log x + 1 ≤ γ * x
  freq : 1 ≤ δ * γ ^ 2 * x
  dec : 3 ≤ δ * x
  rare : -log δ ≤ x

variable {D Q : ℕ} {γ δ x : ℝ}

lemma Ready.xpos (H : Ready D γ δ x) : 0 < x := by linarith only [H.xbig]

theorem eventually_ready (hD : 0 < D) (hg : 0 < γ) (hgr : γ < rate) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Ready D γ δ x := by
  filter_upwards [eventually_ge_atTop (200000 : ℝ), eventually_ge_atTop (16 * (D : ℝ)),
    (tendsto_id.const_mul_atTop hg).eventually_ge_atTop 100,
    (tendsto_sqrt_atTop.const_mul_atTop hg).eventually_ge_atTop 2,
    (tendsto_id.const_mul_atTop (show 0 < δ * γ ^ 2 by positivity)).eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop 3,
    eventually_ge_atTop (-log δ)] with x hx hd h1 h2 h3 h4 h5
  refine ⟨hD, hg, hgr, hδ, hx, hd, h1, ?_, h3, h4, h5⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hx0)
  rw [log_sqrt hx0.le] at hlog
  have hv := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x)
  rw [mul_assoc γ, ← sq, sq_sqrt hx0.le] at hv
  linarith only [hv, hlog]

lemma Ready.m_lower (H : Ready D γ δ x) : exp (x / 10) / 2 ≤ (order x : ℝ) := by
  have h : exp (x / 10) < (order x : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [h, H.xbig, add_one_le_exp (x / 10)]

lemma order_bound (x : ℝ) : (order x : ℝ) ≤ exp (x / 10) :=
  Nat.floor_le (exp_pos _).le

lemma Ready.mpos (H : Ready D γ δ x) : 0 < order x :=
  Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.m_lower)

lemma Ready.log_m (H : Ready D γ δ x) :
    x / 10 - 1 ≤ log (order x) ∧ log (order x) ≤ x / 10 := by
  have hl := log_le_log (by positivity) H.m_lower
  rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at hl
  refine ⟨by linarith only [hl, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)], ?_⟩
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr H.mpos)).mpr (order_bound x)

lemma Ready.x_le_m (H : Ready D γ δ x) : x ≤ (order x : ℝ) := by
  rw [← log_le_log_iff H.xpos (Nat.cast_pos.mpr H.mpos)]
  have h := mul_le_mul_of_nonneg_right H.gsmall.le H.xpos.le
  unfold rate slope at h
  linarith only [h, H.log_m.1, H.lg, H.xpos]

lemma Ready.m_big (H : Ready D γ δ x) : 8 ≤ order x ∧ D ≤ order x := by
  constructor
  · exact_mod_cast (show (8 : ℝ) ≤ order x by linarith only [H.x_le_m, H.xbig])
  · exact_mod_cast (show (D : ℝ) ≤ order x by linarith only [H.x_le_m, H.dx, H.xpos])

lemma Ready.supply (H : Ready D γ δ x) :
    2 ≤ slope * x ∧ slope * x + 1 ≤ x ∧ 120 * (slope * x) ≤ log (order x) - 1 := by
  unfold slope
  constructor
  · linarith only [H.xbig]
  constructor
  · linarith only [H.xbig]
  · linarith only [H.xbig, H.log_m.1]

lemma Ready.left (H : Ready D γ δ x) :
    (slope - 3 * γ) * x ≤ (lower x γ : ℝ) ∧ (lower x γ : ℝ) + 1 + γ * x ≤ slope * x := by
  have h0 : 0 ≤ slope - 2 * γ := by have := H.gsmall; unfold rate at this; linarith [H.gpos]
  unfold lower
  constructor
  · linarith only [H.gx, Nat.lt_floor_add_one ((slope - 2 * γ) * x)]
  · linarith only [H.gx, Nat.floor_le (mul_nonneg h0 H.xpos.le)]

lemma Ready.right (H : Ready D γ δ x) :
    slope * x + 1 + γ * x ≤ (upper x γ : ℝ) ∧ (upper x γ : ℝ) ≤ (slope + 3 * γ) * x ∧ upper x γ ≤
      order x := by
  have h0 : 0 ≤ slope + 2 * γ := by unfold slope; have := H.gpos; positivity
  unfold upper
  constructor
  · linarith only [H.gx, Nat.le_ceil ((slope + 2 * γ) * x)]
  constructor
  · linarith only [H.gx, Nat.ceil_lt_add_one (mul_nonneg h0 H.xpos.le)]
  · apply Nat.ceil_le.mpr
    exact (mul_le_of_le_one_left H.xpos.le
      (by have := H.gsmall; unfold rate slope at *; linarith only [this])).trans H.x_le_m

end Chowla.Divisors
