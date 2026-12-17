/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Balanced
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Checker
import Mathlib.Tactic.FieldSimp

/-! # Integer tests for the balanced hook bound -/

public section

namespace LiebAll.Cycles.Shape

open Real Finset Lieb

variable {n h w q r a b : ℕ}

/-- The integer slope inequality in the relaxed hook estimate. -/
@[expose] def slopeCheck (h w q : ℕ) : Bool :=
  decide ((w+q+2*h)^(w-h) * h^h ≤ (2*(h+1))^(w-h) * (h+2*(w-h))^h)

theorem slopeCheck_sound (hh : 0 < h) (hw : h ≤ w) (ht : slopeCheck h w q = true) :
    (w-h:ℝ)*extra w q h ≤ h*log (((h:ℝ)+2*(w-h))/h) := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hw' : (h:ℝ) ≤ w := Nat.cast_le.mpr hw
  have hr : (((w:ℝ)+q+2*h)/(2*(h+1)))^(w-h) ≤
      (((h:ℝ)+2*(w-h))/h)^h := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm _ ((2 * ((h : ℝ) + 1)) ^ _)]
    rw [← Nat.cast_sub hw]
    exact_mod_cast of_decide_eq_true ht
  have hl := log_le_log (by positivity) hr
  have he : extra w q h = log (((w:ℝ)+q+2*h)/(2*(h+1))) := by
    rw [extra, ← log_div (by unfold avg; positivity) (by positivity), avg]
    congr 1
    field_simp
  rwa [log_pow, log_pow, Nat.cast_sub hw, ← he] at hl

/-- Checks the factorial comparison for the two adjacent rectangular shapes. -/
@[expose] def rectCheck (n h q r a b : ℕ) : Bool :=
  decide ((rect q h ^ (h-r) * rect (q+1) h ^ r)^2 * scale ≤
    (rect 0 h ^ h)^2 * n.factorial^h * lower (a*n*h) b)

/-- Combines the slope and rectangle checks for the hook-product bound. -/
@[expose] def hookCheck (n h w a b : ℕ) : Bool :=
  slopeCheck h w (n/h) && rectCheck n h (n/h) (n%h) a b

theorem rectCheck_log (hb : 0 < b) (hr : r < h) (ht : rectCheck n h q r a b = true) :
    2 * (((h:ℝ)-r)*log (rect q h : ℝ) + r*log (rect (q+1) h : ℝ) -
        h*log (rect 0 h : ℝ)) ≤
      h * log (n.factorial : ℝ) + (a:ℝ)*n*h/b := by
  have h₀ : (0:ℝ) < rect 0 h := Nat.cast_pos.mpr (rect_pos 0 h)
  have h₁ : (0:ℝ) < rect q h := Nat.cast_pos.mpr (rect_pos q h)
  have h₂ : (0:ℝ) < rect (q+1) h := Nat.cast_pos.mpr (rect_pos (q+1) h)
  have h₃ : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h₄ : (0:ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have he : ((rect q h : ℝ) ^ (h-r) * (rect (q+1) h : ℝ)^r)^2 ≤
      ((rect 0 h : ℝ)^h)^2 * (n.factorial : ℝ)^h * exp ((a:ℝ)*n*h/b) := by
    apply le_of_mul_le_mul_right _ h₄
    rw [mul_assoc _ (exp _) _, mul_comm (exp _)]
    have hl := lower_le (a*n*h) b hb
    rw [Nat.cast_mul, Nat.cast_mul] at hl
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
    exact_mod_cast of_decide_eq_true ht
  have hl := log_le_log (by positivity) he
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub hr.le, Nat.cast_ofNat] at hl
  linarith only [hl]

theorem hookCheck_sound (μ : YoungDiagram) (hn : μ.card = n) (hμ : μ.colLen 0 ≤ h)
    (hh : 0 < h) (hs : h * h ≤ n) (hu : ∀ i : Fin h, h ≤ μ.rowLen i)
    (hw : μ.rowLen 0 ≤ w) (hb : 0 < b) (ht : hookCheck n h w a b = true) :
    (n.factorial : ℝ) / (sytCount μ : ℝ)^2 ≤ exp (a / (b:ℝ) * n) := by
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp ht
  have hhw : h ≤ w := (hu ⟨0,hh⟩).trans hw
  have hq : h ≤ n/h := (Nat.le_div_iff_mul_le hh).mpr hs
  have h₁ := log_hooks_le μ hμ hu hw hhw hq (Nat.mod_lt n hh)
    (hn.trans (Nat.div_add_mod n h).symm) (slopeCheck_sound hh hhw hc)
  have h₂ := rectCheck_log hb (Nat.mod_lt n hh) hr
  have hf : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hp : 0 < hooks μ := prod_hookLength_pos μ
  have hsyt : (sytCount μ : ℝ) = (n.factorial : ℝ) / hooks μ := by
    rw [eq_div_iff hp.ne']
    have h := sytCount_mul_prod_hookLength μ
    rw [hn] at h
    unfold hooks
    exact_mod_cast h
  rw [hsyt]
  change (n.factorial : ℝ) / ((n.factorial : ℝ)/hooks μ)^2 ≤ _
  rw [← log_le_iff_le_exp (by positivity), log_div hf.ne' (by positivity), log_pow,
    log_div hf.ne' hp.ne', Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : (0:ℝ) < h)
  rw [show (h:ℝ) * (a / (b:ℝ) * n) = (a:ℝ)*n*h/b by ring]
  linarith only [h₁,h₂]

end LiebAll.Cycles.Shape
