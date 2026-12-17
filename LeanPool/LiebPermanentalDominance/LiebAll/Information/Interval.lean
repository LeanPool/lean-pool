/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Search

/-! # Interpolation between the checked endpoints -/

public section
namespace Lieb.Information
open Scalar

variable {i : ℕ} {W Y S : ℝ}

theorem larger_val (x y : Frac) : (larger x y).val = max x.val y.val := by
  simp only [larger, Frac.le_iff, max_def]
  split <;> rfl

theorem eval_le (p : Trial) (x : Frac) (_hw : 0 ≤ W) (hs : 0 ≤ S)
    (he : (p.credit.val - p.offset.val) * W + (p.gain.val - p.loss.val) * (x.val * W) ≤ S) :
    (p.eval x).val * W ≤ S := by
  unfold Trial.eval
  by_cases h : (p.offset + p.loss*x).val ≤ (p.credit + p.gain*x).val
  · rw [Frac.val_sub h]
    simp only [Frac.val_add, Frac.val_mul]
    linarith
  · have hc := mt Frac.le_iff.mp h
    unfold Frac.le at hc
    simp only [decide_eq_true_eq, not_le] at hc
    have hz : (p.credit+p.gain*x - (p.offset+p.loss*x)).num = 0 := Nat.sub_eq_zero_of_le hc.le
    rw [Frac.val, hz, Nat.cast_zero, zero_div, zero_mul]
    exact hs

theorem endpoints_le (p : Trial) (x y : Frac) (hw : 0 ≤ W) (hs : 0 ≤ S)
    (hx : x.val * W ≤ Y) (hy : Y ≤ y.val * W)
    (h : (p.credit.val - p.offset.val) * W + (p.gain.val - p.loss.val) * Y ≤ S) :
    ((p.eval x).min (p.eval y)).val * W ≤ S := by
  rw [Frac.val_min, min_mul_of_nonneg _ _ hw]
  rcases le_total 0 (p.gain.val-p.loss.val) with he|he
  · exact min_le_of_left_le (eval_le p x hw hs ((add_le_add_right
      (mul_le_mul_of_nonneg_left hx he) _).trans h))
  · exact min_le_of_right_le (eval_le p y hw hs ((add_le_add_right
      (mul_le_mul_of_nonpos_left hy he) _).trans h))

theorem factor_val {h : Frac} (hh : h.val < 1) : (pFactor h).val = penalty h.val := by
  have hf : (5:Frac).val = 5 := by simpa using Frac.val_lit 5
  have h₀ : 0 < (5:Frac).val := by rw [hf]; norm_num
  have he : (2*h/5).val = 2*h.val/5 := by rw [Frac.val_div _ h₀, Frac.val_mul, hf, Frac.two]
  have hb : (2*h/5).val < (1:Frac).val := by rw [he, Frac.one]; linarith
  have hc : 0 < (1-2*h/5).val := by rw [Frac.val_sub hb.le]; exact sub_pos.mpr hb
  rw [pFactor, Frac.val_add, Frac.val_div _ hc, Frac.val_sub hb.le, he, Frac.one]
  rfl

theorem candidate_bound (R : Frac) (hi : OnGrid i) (_hR : 0 < R.val)
    (hr : Rate (point i).val (point (i + 1)).val R.val W Y S)
    (a x y : Frac) (hx : x.val * W ≤ Y) (hy : Y ≤ y.val * W) (j : ℕ) :
    let p := affine R (point i) (point (i+1)) a (candidate i j)
    ((p.eval x).min (p.eval y)).val * W ≤ R.val*S := by
  obtain ⟨hl,hlh,hh⟩ := endpoints hi
  have hs : 0 ≤ R.val*S := by
    apply nonneg_of_mul_nonneg_right _ (hl.trans hlh)
    rw [← mul_assoc, mul_comm _ R.val]
    exact hr.nonneg.trans hr.direct
  have hu : (point (i+1)).val ≤ (1:Frac).val := hh.le.trans_eq Frac.one.symm
  have hu' := hlh.le.trans hu
  let b := candidate i j
  have hb := hr.bound b.m.val b.v.val b.m.nonneg b.v.nonneg
    (fun _ h₁ h₂ => makeLine_sound hi _ h₁ h₂) a.val
  refine endpoints_le _ _ _ (hr.nonneg.trans hr.le) hs hx hy ?_
  simp only [affine, Frac.val_add, Frac.val_mul, Frac.two, factor_val hh,
    Frac.val_sub hu, Frac.val_sub hu', Frac.one]
  unfold b at hb
  linarith only [hb]

theorem scoreAt_bound (R : Frac) (hi : OnGrid i) (hR : 0 < R.val)
    (hr : Rate (point i).val (point (i + 1)).val R.val W Y S) (y : Frac) :
    (scoreAt R (point i) (point (i+1)) (candidate i 0) (candidate i 1) y).val * W ≤ S := by
  have hw := hr.nonneg.trans hr.le
  obtain ⟨hl,hlh,_⟩ := endpoints hi
  have hh := hl.trans hlh
  let a := tangent (point i) (point (i+1)) y
  have hx : (0:Frac).val*W ≤ Y := by simpa using hr.nonneg
  have hu : Y ≤ (1:Frac).val*W := by simpa using hr.le
  dsimp only [scoreAt]
  rw [Frac.val_div _ hR, div_mul_eq_mul_div, div_le_iff₀ hR, mul_comm S,
    Frac.val_min, min_mul_of_nonneg _ _ hw]
  rcases le_total Y (y.val*W) with h|h
  · apply min_le_of_left_le
    rw [larger_val, max_mul_of_nonneg _ _ hw]
    exact max_le (candidate_bound R hi hR hr a 0 y hx h 0) (candidate_bound R hi hR hr a 0 y hx h 1)
  · apply min_le_of_right_le
    rw [larger_val, max_mul_of_nonneg _ _ hw, larger_val, max_mul_of_nonneg _ _ hw]
    refine max_le ?_ (max_le (candidate_bound R hi hR hr a y 1 h hu 0)
      (candidate_bound R hi hR hr a y 1 h hu 1))
    rw [Frac.val_div _ hh, div_mul_eq_mul_div, div_le_iff₀ hh, mul_right_comm]
    exact h.trans hr.direct

theorem units_pos : 0 < units := by decide

theorem ticks_bound (R : Frac) (hi : OnGrid i) (hR : 0 < R.val)
    (hr : Rate (point i).val (point (i + 1)).val R.val W Y S) :
    (ticks R i : ℝ) / units * W ≤ S := by
  have hl : (ticks R i : ℝ)/units ≤ (slope R i).val := by
    rw [Frac.val, div_le_div_iff₀ (Nat.cast_pos.mpr units_pos) (Frac.den_pos _),
      mul_comm _ (units:ℝ)]
    exact_mod_cast (Nat.div_mul_le_self ((slope R i).num * units) (slope R i).den).trans_eq
      (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_right hl (hr.nonneg.trans hr.le)).trans (scoreAt_bound R hi hR hr _)

end Lieb.Information
