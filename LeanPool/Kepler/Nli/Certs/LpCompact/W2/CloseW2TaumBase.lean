/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Shared helpers for Wave W2 Taum closures (`CloseW2Taum82`).
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.HelpersW2

/-! # Rational bounds for the W2 certificate replay -/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_075)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Filter
open scoped Topology BigOperators



theorem fin6_val (x : Fin 6 → ℝ) :
    x ⟨0, by decide⟩ = x 0 ∧ x ⟨1, by decide⟩ = x 1 ∧ x ⟨2, by decide⟩ = x 2 ∧
    x ⟨3, by decide⟩ = x 3 ∧ x ⟨4, by decide⟩ = x 4 ∧ x ⟨5, by decide⟩ = x 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Compare encoded rationals by cross multiplication of their positive denominators. -/
def qrLeB (a b : QR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

theorem qrLeB_sound (a b : QR) (h : qrLeB a b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold qrLeB at h; simp only [decide_eq_true_eq] at h
  rw [qrToQ_eq_real, qrToQ_eq_real]
  have da : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have db : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ da db]
  have hr : ((a.n * ((b.d : Int) + 1) : Int) : ℝ) ≤ ((b.n * ((a.d : Int) + 1) : Int) : ℝ) := by
    exact_mod_cast h
  push_cast at hr; linarith

/-- Exact rational parameter for certificate replay for upstream entry `qr2`. -/
def qr2 : QR := ⟨2, 0⟩
/-- Exact rational parameter for certificate replay for upstream entry `qr252`. -/
def qr252 : QR := ⟨63, 24⟩
/-- Exact rational parameter for certificate replay for upstream entry `qrS8Hi`. -/
def qrS8Hi : QR := ⟨2828427124747, 999999999999⟩

theorem qr2_val : (qrToQ qr2 : ℝ) = 2 := by rw [qrToQ_eq_real]; norm_num [qr2]
theorem qr252_val : (qrToQ qr252 : ℝ) = 63 / 25 := by rw [qrToQ_eq_real]; norm_num [qr252]
theorem qrS8Hi_val : (qrToQ qrS8Hi : ℝ) = 2828427124747 / 1000000000000 := by
  rw [qrToQ_eq_real]
  norm_num [qrS8Hi]

-- =========================================================================
-- WHALE 1: `nliLp_7931207804` (`lpIneqStatement_066`, 10 stages)
-- =========================================================================

end Kepler.Nli.LpCompact.W2
