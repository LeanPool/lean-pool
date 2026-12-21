/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.HookCheck
import Mathlib.Tactic.FieldSimp

/-! # A hook bound allowing an extra cost per cell outside the square

For the upper order bands the width can be large enough that the
Vandermonde gain does not cover the full difference of slopes in the
factorial bound. Charge an extra tenth per cell outside the square.
-/

public section

namespace LiebAll.Cycles.Shape

open Real Finset Lieb

variable {n h q r w : ℕ}

theorem extra_tenth (hh : 12 ≤ h) (hw : h ≤ w) (hq : h ≤ q) :
    0 ≤ extra w q h - 1/10 := by
  have h₁ : (12:ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (h:ℝ) ≤ w := by exact_mod_cast hw
  have h₃ : (h:ℝ) ≤ q := by exact_mod_cast hq
  have ha : 0 < avg w q h := by unfold avg; linarith
  have he := log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < h+1) ha)
  rw [log_div (by positivity) ha.ne'] at he
  have hu : ((h:ℝ)+1)/avg w q h ≤ 9/10 := by
    rw [div_le_iff₀ ha]
    unfold avg
    linarith
  unfold extra
  linarith only [he,hu]

theorem positive_sum_le (u : Fin h → ℝ) (hu : ∀ i, (h : ℝ) ≤ u i)
    (hs : h * h ≤ n) (he : ∑ i, u i = (n : ℝ)) :
    (∑ i, max ((h:ℝ)*u i - ∑ j, u j) 0) ≤ h*((n:ℝ)-h*h) := by
  have ht : (h:ℝ)*h ≤ n := by exact_mod_cast hs
  have hi (i : Fin h) (_ : i ∈ univ) :
      max ((h:ℝ)*u i - ∑ j, u j) 0 ≤ h*(u i-h) := by
    rw [he, mul_sub]
    exact max_le (sub_le_sub_left ht _)
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg _)))
  apply (sum_le_sum hi).trans
  rw [← mul_sum, sum_sub_distrib, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem loose_log_hooks_le (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ h)
    (hu : ∀ i : Fin h, h ≤ μ.rowLen i) (hw : μ.rowLen 0 ≤ w)
    (hh : 12 ≤ h) (hhw : h ≤ w) (hq : h ≤ q) (hr : r < h) (he : μ.card = h*q+r)
    (hs : h*h ≤ μ.card)
    (hslope : (w-h:ℝ)*(extra w q h-1/10) ≤ h*log (((h:ℝ)+2*(w-h))/h)) :
    h * log (hooks μ) ≤
      ((h:ℝ)-r)*log (rect q h : ℝ) + r*log (rect (q+1) h : ℝ) -
        h*log (rect 0 h : ℝ) + h*((μ.card:ℝ)-h*h)/10 := by
  let u (i : Fin h) := μ.rowLen i
  let b (i : Fin h) := h-1-i.val
  have hh' : 0 < h := by omega
  have hu' (i : Fin h) : u i ≤ w := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hw
  have he' : ∑ i, u i = μ.card := by
    unfold u
    rw [Fin.sum_univ_eq_sum_range μ.rowLen, ← YoungAux.card_eq_sum_rowLen μ hμ]
  have hb (i : Fin h) : b i < h := by unfold b; omega
  have hf := sum_fac_le u b hu hu' hb hr (he'.trans he)
  have hg := gap_sum_ge (fun i => (u i:ℝ))
    (fun i j hij => Nat.cast_le.mpr (μ.rowLen_anti i j hij)) hh'
    (fun i j => sub_le_sub (Nat.cast_le.mpr (hu' i)) (Nat.cast_le.mpr (hu j)))
    (extra_tenth hh hhw hq) hslope
  have hp := positive_sum_le (fun i => (u i:ℝ))
    (fun i => Nat.cast_le.mpr (hu i)) hs (by exact_mod_cast he')
  rw [div_le_iff₀ (Nat.cast_pos.mpr hh'), ← logGaps_diff μ, logGaps_bot] at hg
  have hl := log_hooks μ hμ
  change log (hooks μ) + logGaps μ h = ∑ i, fac (u i + b i) at hl
  rw [← hl, show (∑ i, fac (q + b i)) = log (rect q h : ℝ) from (log_rect ..).symm,
    show (∑ i, fac (q+1 + b i)) = log (rect (q+1) h : ℝ) from (log_rect ..).symm] at hf
  linarith only [hf,hg,hp]

/-- The relaxed slope inequality with a scaled lower correction in the hook comparison. -/
@[expose] def looseSlope (h w q : ℕ) : Bool :=
  decide ((w+q+2*h)^(w-h) * h^h * scale ≤
    (2*(h+1))^(w-h) * (h+2*(w-h))^h * lower (w-h) 10)

theorem looseSlope_sound (hh : 0 < h) (hw : h ≤ w) (ht : looseSlope h w q = true) :
    (w-h:ℝ)*(extra w q h - 1/10) ≤ h*log (((h:ℝ)+2*(w-h))/h) := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hw' : (h:ℝ) ≤ w := Nat.cast_le.mpr hw
  have hr : (((w:ℝ)+q+2*h)/(2*(h+1)))^(w-h) ≤
      (((h:ℝ)+2*(w-h))/h)^h * exp ((w-h:ℝ)/10) := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity), mul_comm _ ((2*((h:ℝ)+1))^_), ← mul_assoc]
    rw [← Nat.cast_sub hw]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr scale_pos : (0:ℝ) < scale)
    have hl := lower_le (w-h) 10 (by decide)
    rw [Nat.cast_ofNat] at hl
    rw [mul_assoc _ (exp _) _, mul_comm (exp _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
    exact_mod_cast of_decide_eq_true ht
  have hl := log_le_log (by positivity) hr
  have he : extra w q h = log (((w:ℝ)+q+2*h)/(2*(h+1))) := by
    rw [extra, ← log_div (by unfold avg; positivity) (by positivity), avg]
    congr 1
    field_simp
  have hp : 0 < ((h:ℝ)+2*(w-h))/h := by have := sub_nonneg.mpr hw'; positivity
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_exp, Nat.cast_sub hw,
    ← he] at hl
  linarith only [hl]

/-- The `(4*n+h*h)/5` term leaves room for the slope loss in twice
the log hook product. -/
@[expose] def looseCheck (n h w : ℕ) : Bool :=
  looseSlope h w (n/h) &&
    decide ((rect (n/h) h ^ (h-n%h) * rect (n/h+1) h ^ (n%h))^2 * scale ≤
      (rect 0 h ^ h)^2 * n.factorial^h * lower ((4*n+h*h)*h) 5)

private theorem loose_log (hr : r < h)
    (ht : (rect q h ^ (h - r) * rect (q + 1) h ^ r) ^ 2 * scale ≤
      (rect 0 h ^ h) ^ 2 * n.factorial ^ h * lower ((4 * n + h * h) * h) 5) :
    2 * (((h:ℝ)-r)*log (rect q h : ℝ) + r*log (rect (q+1) h : ℝ) -
        h*log (rect 0 h : ℝ)) ≤
      h * log (n.factorial : ℝ) + (4*(n:ℝ)+h*h)*h/5 := by
  have h₀ : (0:ℝ) < rect 0 h := Nat.cast_pos.mpr (rect_pos 0 h)
  have h₁ : (0:ℝ) < rect q h := Nat.cast_pos.mpr (rect_pos q h)
  have h₂ : (0:ℝ) < rect (q+1) h := Nat.cast_pos.mpr (rect_pos (q+1) h)
  have h₃ : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h₄ : (0:ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have he : ((rect q h : ℝ) ^ (h-r) * (rect (q+1) h : ℝ)^r)^2 ≤
      ((rect 0 h : ℝ)^h)^2 * (n.factorial : ℝ)^h * exp ((4*(n:ℝ)+h*h)*h/5) := by
    apply le_of_mul_le_mul_right _ h₄
    rw [mul_assoc _ (exp _) _, mul_comm (exp _)]
    have hl := lower_le ((4*n+h*h)*h) 5 (by decide)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hl
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
    exact_mod_cast ht
  have hl := log_le_log (by positivity) he
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub hr.le, Nat.cast_ofNat] at hl
  linarith only [hl]

theorem looseCheck_sound (μ : YoungDiagram) (hn : μ.card = n) (hμ : μ.colLen 0 ≤ h)
    (hh : 12 ≤ h) (hs : h * h ≤ n) (hu : ∀ i : Fin h, h ≤ μ.rowLen i)
    (hw : μ.rowLen 0 ≤ w) (ht : looseCheck n h w = true) :
    (n.factorial : ℝ) / (sytCount μ : ℝ)^2 ≤ exp n := by
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp ht
  have hh' : 0 < h := by omega
  have hhw : h ≤ w := (hu ⟨0,hh'⟩).trans hw
  have hq : h ≤ n/h := (Nat.le_div_iff_mul_le hh').mpr hs
  have h₁ := loose_log_hooks_le μ hμ hu hw hh hhw hq (Nat.mod_lt n hh')
    (hn.trans (Nat.div_add_mod n h).symm) (hs.trans_eq hn.symm) (looseSlope_sound hh' hhw hc)
  rw [hn] at h₁
  have h₂ := loose_log (n := n) (q := n/h) (Nat.mod_lt n hh') (of_decide_eq_true hr)
  have hf : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hp : 0 < hooks μ := prod_hookLength_pos μ
  have hsyt : (sytCount μ : ℝ) = (n.factorial : ℝ) / hooks μ := by
    rw [eq_div_iff hp.ne']
    have h := sytCount_mul_prod_hookLength μ
    rw [hn] at h
    unfold hooks
    exact_mod_cast h
  rw [hsyt, ← log_le_iff_le_exp (by positivity), log_div hf.ne' (by positivity), log_pow,
    log_div hf.ne' hp.ne', Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh' : (0:ℝ) < h)
  linarith only [h₁,h₂]

end LiebAll.Cycles.Shape
