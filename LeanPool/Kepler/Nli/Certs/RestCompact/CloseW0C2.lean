/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestQITNPEA111
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestZTGIJCF41001

/-!
# Close W0C2

Kepler.Nli.RestCompact.CloseW0C2 — Unconditional True-Standard-Three Closure
of `nliRestZTGIJCF4_0_0_1_1` (35 trees on `{1, 2, 3}`, `.z2_12_45`/`.id` + `b0_2` pure rad2)
and `nliRestZTGIJCF4_1_0_0_1` (40 trees on `{1, 3, 4}`, `.z2_14_25`/`.id`).

Refactored with `decide +kernel` `BoxOK`/`BoxLmOK`/`boxSubBool` checkers and per-band
helpers (eliminating 1,050+ `norm_num` and 8x `rcases`/`linarith` blowups).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0C2

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrVal_le cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B


/-! ## 0. Zero-Overhead `decide +kernel` Box Helpers -/

private def q2 : OxI.QR := ⟨2, 0⟩
private def qHmLo : OxI.QR := ⟨4927, 1999⟩
private def qHmHi : OxI.QR := ⟨15397, 6249⟩
private def qH0 : OxI.QR := ⟨63, 24⟩
private def qHp : OxI.QR := ⟨6627, 2499⟩
private def qS8 : OxI.QR := ⟨22627417, 7999999⟩

private theorem qrLe_toR {a b : OxI.QR} (h : OxI.QR.le a b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_le a b).mp h

private def boxOKBool (b : CBox6) : Bool :=
  OxI.QR.le qHmLo (b.lo 0) && OxI.QR.le (b.hi 0) qHp &&
  (List.finRange 6).all fun i => OxI.QR.le q2 (b.lo i) && OxI.QR.le (b.hi i) qS8

private theorem boxOK_of_bool (b : CBox6) (h : boxOKBool b = true) : BoxOK b := by
  simp only [boxOKBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h0l : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ) := by
    have := qrLe_toR h.1.1; simp only [qHmLo, qrToQ_toR] at this; norm_num at this ⊢; linarith
  have h0h : (qrToQ (b.hi 0) : ℝ) ≤ 2.6508 := by
    have := qrLe_toR h.1.2; simp only [qHp, qrToQ_toR] at this; norm_num at this ⊢; linarith
  refine ⟨h0l, h0h, fun i => ?_, fun i => ?_⟩
  · have := qrLe_toR (h.2 i).1; simp only [q2, qrToQ_toR] at this; norm_num at this ⊢; linarith
  · have := qrLe_toR (h.2 i).2; simp only [qS8, qrToQ_toR] at this; norm_num at this ⊢; linarith

private def boxLmOKBool (cfg : RestFormulaCfg) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    if cfg.lmMask i then OxI.QR.le (b.hi i) qH0 else OxI.QR.le qH0 (b.lo i)

private theorem boxLmOK_of_bool (cfg : RestFormulaCfg) (b : CBox6) (h : boxLmOKBool cfg b = true) :
    BoxLmOK cfg b := by
  simp only [boxLmOKBool, List.all_eq_true, List.mem_finRange, true_implies] at h
  intro x hx i
  have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
  have hi := h i
  cases hm : cfg.lmMask i
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    have hle := qrLe_toR hi; simp only [qH0, qrToQ_toR] at hle; norm_num at hle
    linarith [two_h0_rat, hxi.1]
  · simp only [hm, ↓reduceIte] at hi ⊢
    have hle := qrLe_toR hi; simp only [qH0, qrToQ_toR] at hle; norm_num at hle
    linarith [two_h0_rat, hxi.2]

private def boxSubBool (lo hi : Fin 6 → OxI.QR) (sup : CBox6) : Bool :=
  (List.finRange 6).all fun i => OxI.QR.le (sup.lo i) (lo i) && OxI.QR.le (hi i) (sup.hi i)

private theorem tBox_mem_of_sub {lo hi : Fin 6 → OxI.QR} {sup : CBox6} {x : Fin 6 → ℝ}
    (hsub : boxSubBool lo hi sup = true)
    (h0 : (qrToQ (lo 0) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (hi 0) : ℝ))
    (h1 : (qrToQ (lo 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ (hi 1) : ℝ))
    (h2 : (qrToQ (lo 2) : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ (hi 2) : ℝ))
    (h3 : (qrToQ (lo 3) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (hi 3) : ℝ))
    (h4 : (qrToQ (lo 4) : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ (hi 4) : ℝ))
    (h5 : (qrToQ (lo 5) : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ (hi 5) : ℝ)) :
    (tBox sup).mem x := by
  simp only [boxSubBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true] at hsub
  intro i
  have hlo := qrLe_toR (hsub i).1
  have hhi := qrLe_toR (hsub i).2
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨le_trans hlo h0.1, le_trans h0.2 hhi⟩
  · exact ⟨le_trans hlo h1.1, le_trans h1.2 hhi⟩
  · exact ⟨le_trans hlo h2.1, le_trans h2.2 hhi⟩
  · exact ⟨le_trans hlo h3.1, le_trans h3.2 hhi⟩
  · exact ⟨le_trans hlo h4.1, le_trans h4.2 hhi⟩
  · exact ⟨le_trans hlo h5.1, le_trans h5.2 hhi⟩

private theorem qr_pin2 {b : CBox6} {k : Fin 6} (h : OxI.QR.le (b.hi k) q2 = true) :
    (qrToQ (b.hi k) : ℝ) ≤ 2 := by
  have := qrLe_toR h; simp only [q2, qrToQ_toR] at this; norm_num at this; linarith

private theorem bnd_eq2 {v : ℝ} (h : v = 2) : (qrToQ q2 : ℝ) ≤ v ∧ v ≤ (qrToQ q2 : ℝ) := by
  simp only [q2, qrToQ_toR]; norm_num; exact ⟨le_of_eq h.symm, le_of_eq h⟩

private theorem bnd_2_hm {v : ℝ} (hl : 2 ≤ v) (hh : v ≤ 2 * hminus) :
    (qrToQ q2 : ℝ) ≤ v ∧ v ≤ (qrToQ qHmHi : ℝ) := by
  simp only [q2, qHmHi, qrToQ_toR]; norm_num; exact ⟨hl, le_trans hh two_hminus_hi_rat⟩

private theorem bnd_hm_h0 {v : ℝ} (hl : 2 * hminus ≤ v) (hh : v ≤ 2 * h0) :
    (qrToQ qHmLo : ℝ) ≤ v ∧ v ≤ (qrToQ qH0 : ℝ) := by
  simp only [qHmLo, qH0, qrToQ_toR]; norm_num; exact ⟨le_trans two_hminus_lo_rat hl, by linarith
    [two_h0_rat]⟩

private theorem bnd_h0_hp {v : ℝ} (hl : 2 * h0 ≤ v) (hh : v ≤ 2 * hplus) :
    (qrToQ qH0 : ℝ) ≤ v ∧ v ≤ (qrToQ qHp : ℝ) := by
  simp only [qH0, qHp, qrToQ_toR]; norm_num; exact ⟨by linarith [two_h0_rat], by linarith
    [two_hplus_rat]⟩

private theorem bnd_h0_s8 {v : ℝ} (hl : 2 * h0 ≤ v) (hh : v ≤ Real.sqrt 8) :
    (qrToQ qH0 : ℝ) ≤ v ∧ v ≤ (qrToQ qS8 : ℝ) := by
  simp only [qH0, qS8, qrToQ_toR]; norm_num; exact ⟨by linarith [two_h0_rat], le_trans hh
    sqrt8_le_rat⟩

private theorem bnd_of_eq {lo hi : OxI.QR} {v a : ℝ} (he : v = a)
    (ha : (qrToQ lo : ℝ) ≤ a ∧ a ≤ (qrToQ hi : ℝ)) :
    (qrToQ lo : ℝ) ≤ v ∧ v ≤ (qrToQ hi : ℝ) := he ▸ ha

private theorem bnd_of_or {lo hi : OxI.QR} {v a b : ℝ} (hor : v = a ∨ v = b)
    (ha : (qrToQ lo : ℝ) ≤ a ∧ a ≤ (qrToQ hi : ℝ))
    (hb : (qrToQ lo : ℝ) ≤ b ∧ b ≤ (qrToQ hi : ℝ)) :
    (qrToQ lo : ℝ) ≤ v ∧ v ≤ (qrToQ hi : ℝ) := by
  rcases hor with rfl | rfl <;> assumption

private theorem hdom_123 {a1 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 2 ∨ i = 3 then 2 else vec6 a1 2 2 2 a5
      a6 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 2 ∨ i = 3 then 2 * hminus else vec6 a1 2 2 2 a5 a6 i)) →
        RestCornerDom x := by
  intro x hx
  have h0e : x 0 = a1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
    0).1)
  have h4e : x 4 = a5 := le_antisymm (by simpa [vec6] using (hx 4).2) (by simpa [vec6] using (hx
    4).1)
  have h5e : x 5 = a6 := le_antisymm (by simpa [vec6] using (hx 5).2) (by simpa [vec6] using (hx
    5).1)
  refine restCornerDom_of_bounds (by linarith [nb17_two_hminus_bounds.1]) (by linarith
    [two_hplus_eq]) (fun i => ?_)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by
      rw [h0e]
      exact le_trans ha1h two_hplus_le_sqrt8⟩
  · have h : 2 ≤ x 1 ∧ x 1 ≤ 2 * hminus := hx 1
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · have h : 2 ≤ x 2 ∧ x 2 ≤ 2 * hminus := hx 2
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · have h : 2 ≤ x 3 ∧ x 3 ≤ 2 * hminus := hx 3
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h4e]; exact ha5h⟩
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h5e]; exact ha6h⟩

private theorem hlm_123 {b0 b4 b5 : Bool} {a1 a5 a6 : ℝ}
    (hm0 : if b0 then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (hm4 : if b4 then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (hm5 : if b5 then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 2 ∨ i = 3 then 2 else vec6 a1 2 2 2 a5
      a6 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 2 ∨ i = 3 then 2 * hminus else vec6 a1 2 2 2 a5 a6 i)) →
      ∀ i : Fin 6, if (cfgZ 2 (vec6 b0 true true true b4 b5)).lmMask i then x i ≤ 2 * h0 else 2 * h0
        ≤ x i := by
  intro x hx i
  have h0e : x 0 = a1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
    0).1)
  have h4e : x 4 = a5 := le_antisymm (by simpa [vec6] using (hx 4).2) (by simpa [vec6] using (hx
    4).1)
  have h5e : x 5 = a6 := le_antisymm (by simpa [vec6] using (hx 5).2) (by simpa [vec6] using (hx
    5).1)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cfgZ, vec6, ↓reduceIte]
  · rw [h0e]; exact hm0
  · have h := (hx 1).2; simp at h; linarith [two_hminus_lt_two_h0]
  · have h := (hx 2).2; simp at h; linarith [two_hminus_lt_two_h0]
  · have h := (hx 3).2; simp at h; linarith [two_hminus_lt_two_h0]
  · rw [h4e]; exact hm4
  · rw [h5e]; exact hm5

private theorem hdom_143 {a1 a3 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 3 then 2 else vec6 a1 2 a3 2 2
      a6 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 3 then 2 * hminus else vec6 a1 2 a3 2 2 a6 i)) →
        RestCornerDom x := by
  intro x hx
  have h0e : x 0 = a1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
    0).1)
  have h2e : x 2 = a3 := le_antisymm (by simpa [vec6] using (hx 2).2) (by simpa [vec6] using (hx
    2).1)
  have h5e : x 5 = a6 := le_antisymm (by simpa [vec6] using (hx 5).2) (by simpa [vec6] using (hx
    5).1)
  refine restCornerDom_of_bounds (by linarith [nb17_two_hminus_bounds.1]) (by linarith
    [two_hplus_eq]) (fun i => ?_)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by
      rw [h0e]
      exact le_trans ha1h two_hplus_le_sqrt8⟩
  · have h : 2 ≤ x 1 ∧ x 1 ≤ 2 * hminus := hx 1
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h2e]; exact ha3h⟩
  · have h : 2 ≤ x 3 ∧ x 3 ≤ 2 * hminus := hx 3
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · have h : 2 ≤ x 4 ∧ x 4 ≤ 2 * hminus := hx 4
    exact ⟨h.1, le_trans h.2 two_hminus_le_sqrt8⟩
  · exact ⟨by linarith [nb17_two_hminus_bounds.1], by rw [h5e]; exact ha6h⟩

private theorem hlm_143 {b0 b2 b5 : Bool} {a1 a3 a6 : ℝ}
    (hm0 : if b0 then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (hm2 : if b2 then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (hm5 : if b5 then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 3 then 2 else vec6 a1 2 a3 2 2
      a6 i) ≤ x i ∧
      x i ≤ (if i = (1 : Fin 6) ∨ i = 4 ∨ i = 3 then 2 * hminus else vec6 a1 2 a3 2 2 a6 i)) →
      ∀ i : Fin 6, if (cfgZ 2 (vec6 b0 true b2 true true b5)).lmMask i then x i ≤ 2 * h0 else 2 * h0
        ≤ x i := by
  intro x hx i
  have h0e : x 0 = a1 := le_antisymm (by simpa [vec6] using (hx 0).2) (by simpa [vec6] using (hx
    0).1)
  have h2e : x 2 = a3 := le_antisymm (by simpa [vec6] using (hx 2).2) (by simpa [vec6] using (hx
    2).1)
  have h5e : x 5 = a6 := le_antisymm (by simpa [vec6] using (hx 5).2) (by simpa [vec6] using (hx
    5).1)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cfgZ, vec6, ↓reduceIte]
  · rw [h0e]; exact hm0
  · have h := (hx 1).2; simp at h; linarith [two_hminus_lt_two_h0]
  · rw [h2e]; exact hm2
  · have h := (hx 3).2; simp at h; linarith [two_hminus_lt_two_h0]
  · have h := (hx 4).2; simp at h; linarith [two_hminus_lt_two_h0]
  · rw [h5e]; exact hm5


/-! ## 1. `nliRestZTGIJCF4_0_0_1_1` (per-band helpers + main closure) -/

private theorem band_0011_b1_0 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h4c : if true then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (h5c : if true then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true true true true true)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb4 := bnd_hm_h0 ha5l h4c; have hb5 := bnd_hm_h0 ha6l h5c
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 true true true true true true)) .z2_12_45 cOxIdx1
    (Or.inl ⟨rfl, rfl⟩) 1 2 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 2 2 a5 a6) (hdom_123 ha1l ha1h ha5l ha5h ha6l
    ha6h) (hlm_123 h0c h4c h5c)
    b1_0_p234_fbase_box b1_0_p234_fbase_tree b1_0_p234_fbase_ok (boxOK_of_bool b1_0_p234_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p234_fbase_box (by decide +kernel)) (fun x hfix
      he1 he2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qHmLo) (hi := vec6 qH0 q2 q2
      q2 qH0 qH0) (sup := b1_0_p234_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide)
      (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2) (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by
      decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide))
      hb5))
    [.deriv 2 (cfgZ 2 (vec6 true true true true true true)), .gamma4 (cfgZ 2 (vec6 true true true
      true true true))] b1_0_p24_f3_box b1_0_p24_f3_tree b1_0_p24_f3_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨2, by decide, rfl⟩
      · exact Or.inr rfl) (boxOK_of_bool
      b1_0_p24_f3_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p24_f3_box (by decide +kernel))
      (qr_pin2 (b := b1_0_p24_f3_box) (k := 1) (by decide +kernel)) (fun x hfix he1 hl2 hh2 he3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qHmLo) (hi := vec6 qH0 q2 qHmHi q2 qH0 qH0)
      (sup := b1_0_p24_f3_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_or (by simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4
      hb5) (bnd_of_or (by simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide))
      hb5 hb4))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true))] b1_0_p23_f4_box b1_0_p23_f4_tree
      b1_0_p23_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p23_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p23_f4_box
      (by decide +kernel)) (fun x hfix he1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2
      qHmLo qHmLo) (hi := vec6 qH0 q2 q2 qHmHi qH0 qH0) (sup := b1_0_p23_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2)
      (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq
      (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true true))] b1_0_p4_f23_box b1_0_p4_f23_tree
      b1_0_p4_f23_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p4_f23_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p4_f23_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      q2 q2 qHmLo qHmLo) (hi := vec6 qH0 qHmHi qHmHi q2 qH0 qH0) (sup := b1_0_p4_f23_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true)), .deriv 2 (cfgZ 2 (vec6 true true true
      true true true))] b1_0_p2_f34_box b1_0_p2_f34_tree b1_0_p2_f34_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨3, by decide, rfl⟩
      · exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p2_f34_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p2_f34_box
      (by decide +kernel)) (qr_pin2 (b := b1_0_p2_f34_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl2 hh2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qHmLo) (hi := vec6 qH0
      q2 qHmHi qHmHi qH0 qH0) (sup := b1_0_p2_f34_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4 hb5)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb4))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true)), .deriv 1 (cfgZ 2 (vec6 true true true
      true true true))] b1_0_pnone_f234_box b1_0_pnone_f234_tree b1_0_pnone_f234_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨3, by decide, rfl⟩
      · exact Or.inl ⟨1, by decide, rfl⟩) (boxOK_of_bool b1_0_pnone_f234_box (by decide +kernel))
      (boxLmOK_of_bool _
      b1_0_pnone_f234_box (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qHmLo) (hi := vec6 qH0 qHmHi qHmHi qHmHi qH0
      qH0) (sup := b1_0_pnone_f234_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq
      (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi2 hi3 => by fin_cases i <;> simp at hi1 hi2 hi3 <;> rfl)
      ha2l ha2h ha3l ha3h ha4l ha4h

private theorem band_0011_b1_1 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h4c : if true then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true true true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb4 := bnd_hm_h0 ha5l h4c; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_id_band_a56 (cfgZ 2 (vec6 true true true true true false)) 1 2 3 (by decide) (by
    decide) (by decide) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 2 2 a5 a6) (hdom_123 ha1l ha1h ha5l ha5h ha6l
    ha6h) (hlm_123 h0c h4c h5c)
    b1_1_p234_fbase_box b1_1_p234_fbase_tree b1_1_p234_fbase_ok (boxOK_of_bool b1_1_p234_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p234_fbase_box (by decide +kernel)) (fun x hfix
      he1 he2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qH0) (hi := vec6 qH0 q2 q2 q2
      qH0 qS8) (sup := b1_1_p234_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2) (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by
      decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide))
      hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false))] b1_1_p34_f2_box b1_1_p34_f2_tree
      b1_1_p34_f2_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p34_f2_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p34_f2_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2
      qHmLo qH0) (hi := vec6 qH0 qHmHi q2 q2 qH0 qS8) (sup := b1_1_p34_f2_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_eq2 he2)
      (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 true true true true true false))] b1_1_p24_f3_box b1_1_p24_f3_tree
      b1_1_p24_f3_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p24_f3_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p24_f3_box
      (by decide +kernel)) (fun x hfix he1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2
      qHmLo qH0) (hi := vec6 qH0 q2 qHmHi q2 qH0 qS8) (sup := b1_1_p24_f3_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_2_hm hl2 hh2)
      (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_p23_f4_box b1_1_p23_f4_tree
      b1_1_p23_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p23_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p23_f4_box
      (by decide +kernel)) (fun x hfix he1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2
      qHmLo qH0) (hi := vec6 qH0 q2 q2 qHmHi qH0 qS8) (sup := b1_1_p23_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2)
      (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq
      (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false))] b1_1_p4_f23_box b1_1_p4_f23_tree
      b1_1_p4_f23_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p4_f23_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p4_f23_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      q2 q2 qHmLo qH0) (hi := vec6 qH0 qHmHi qHmHi q2 qH0 qS8) (sup := b1_1_p4_f23_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_p3_f24_box b1_1_p3_f24_tree
      b1_1_p3_f24_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p3_f24_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p3_f24_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      q2 q2 qHmLo qH0) (hi := vec6 qH0 qHmHi q2 qHmHi qH0 qS8) (sup := b1_1_p3_f24_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_eq2 he2) (bnd_2_hm hl3 hh3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_p2_f34_box b1_1_p2_f34_tree
      b1_1_p2_f34_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p2_f34_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p2_f34_box
      (by decide +kernel)) (fun x hfix he1 hl2 hh2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      q2 q2 qHmLo qH0) (hi := vec6 qH0 q2 qHmHi qHmHi qH0 qS8) (sup := b1_1_p2_f34_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1)
      (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_pnone_f234_box
      b1_1_pnone_f234_tree b1_1_pnone_f234_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩) (boxOK_of_bool b1_1_pnone_f234_box (by decide +kernel))
        (boxLmOK_of_bool _
      b1_1_pnone_f234_box (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qHmLo qH0) (hi := vec6 qH0 qHmHi qHmHi qHmHi qH0
      qS8) (sup := b1_1_pnone_f234_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq
      (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi2 hi3 => by fin_cases i <;> simp at hi1 hi2 hi3 <;> rfl)
      ha2l ha2h ha3l ha3h ha4l ha4h

private theorem band_0011_b1_2 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h4c : if false then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true true true false false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb4 := bnd_h0_s8 h4c ha5h; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 true true true true false false)) .z2_12_45 cOxIdx1
    (Or.inl ⟨rfl, rfl⟩) 1 2 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 2 2 a5 a6) (hdom_123 ha1l ha1h ha5l ha5h ha6l
    ha6h) (hlm_123 h0c h4c h5c)
    b1_2_p234_fbase_box b1_2_p234_fbase_tree b1_2_p234_fbase_ok (boxOK_of_bool b1_2_p234_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p234_fbase_box (by decide +kernel)) (fun x hfix
      he1 he2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qH0 qH0) (hi := vec6 qH0 q2 q2 q2
      qS8 qS8) (sup := b1_2_p234_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2) (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by
      decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide))
      hb5))
    [.deriv 2 (cfgZ 2 (vec6 true true true true false false))] b1_2_p24_f3_box b1_2_p24_f3_tree
      b1_2_p24_f3_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p24_f3_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p24_f3_box
      (by decide +kernel)) (qr_pin2 (b := b1_2_p24_f3_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qH0 qH0) (hi := vec6 qH0 q2
      qHmHi q2 qS8 qS8) (sup := b1_2_p24_f3_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4 hb5)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb4))
    [.deriv 3 (cfgZ 2 (vec6 true true true true false false))] b1_2_p23_f4_box b1_2_p23_f4_tree
      b1_2_p23_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p23_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p23_f4_box
      (by decide +kernel)) (fun x hfix he1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2
      qH0 qH0) (hi := vec6 qH0 q2 q2 qHmHi qS8 qS8) (sup := b1_2_p23_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2)
      (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq
      (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true false false))] b1_2_p4_f23_box b1_2_p4_f23_tree
      b1_2_p4_f23_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p4_f23_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p4_f23_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      q2 q2 qH0 qH0) (hi := vec6 qH0 qHmHi qHmHi q2 qS8 qS8) (sup := b1_2_p4_f23_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 true true true true false false))] b1_2_p2_f34_box b1_2_p2_f34_tree
      b1_2_p2_f34_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p2_f34_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p2_f34_box
      (by decide +kernel)) (qr_pin2 (b := b1_2_p2_f34_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl2 hh2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qH0 qH0) (hi := vec6 qH0 q2
      qHmHi qHmHi qS8 qS8) (sup := b1_2_p2_f34_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4 hb5)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb4))
    [.deriv 1 (cfgZ 2 (vec6 true true true true false false))] b1_2_pnone_f234_box
      b1_2_pnone_f234_tree b1_2_pnone_f234_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩) (boxOK_of_bool b1_2_pnone_f234_box (by decide +kernel))
        (boxLmOK_of_bool _
      b1_2_pnone_f234_box (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 q2 q2 qH0 qH0) (hi := vec6 qH0 qHmHi qHmHi qHmHi qS8 qS8)
      (sup := b1_2_pnone_f234_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide)
      (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4
      (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi2 hi3 => by fin_cases i <;> simp at hi1 hi2 hi3 <;> rfl)
      ha2l ha2h ha3l ha3h ha4l ha4h

private theorem band_0011_b0_0 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if false then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h4c : if true then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (h5c : if true then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 false true true true true true)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hb0 := bnd_h0_hp h0c ha1h; have hb4 := bnd_hm_h0 ha5l h4c; have hb5 := bnd_hm_h0 ha6l h5c
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 false true true true true true)) .z2_12_45 cOxIdx1
    (Or.inl ⟨rfl, rfl⟩) 1 2 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 2 2 a5 a6) (hdom_123 ha1l ha1h ha5l ha5h ha6l
    ha6h) (hlm_123 h0c h4c h5c)
    b0_0_p234_fbase_box b0_0_p234_fbase_tree b0_0_p234_fbase_ok (boxOK_of_bool b0_0_p234_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p234_fbase_box (by decide +kernel)) (fun x hfix
      he1 he2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qHmLo) (hi := vec6 qHp q2 q2 q2
      qH0 qH0) (sup := b0_0_p234_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2) (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by
      decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide))
      hb5))
    [.deriv 2 (cfgZ 2 (vec6 false true true true true true))] b0_0_p24_f3_box b0_0_p24_f3_tree
      b0_0_p24_f3_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p24_f3_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p24_f3_box
      (by decide +kernel)) (qr_pin2 (b := b0_0_p24_f3_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qHmLo) (hi := vec6 qHp q2
      qHmHi q2 qH0 qH0) (sup := b0_0_p24_f3_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4 hb5)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb4))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true true))] b0_0_p23_f4_box b0_0_p23_f4_tree
      b0_0_p23_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p23_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p23_f4_box
      (by decide +kernel)) (fun x hfix he1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2
      qHmLo qHmLo) (hi := vec6 qHp q2 q2 qHmHi qH0 qH0) (sup := b0_0_p23_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2)
      (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq
      (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true true))] b0_0_p4_f23_box b0_0_p4_f23_tree
      b0_0_p4_f23_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p4_f23_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p4_f23_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2
      q2 qHmLo qHmLo) (hi := vec6 qHp qHmHi qHmHi q2 qH0 qH0) (sup := b0_0_p4_f23_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 false true true true true true))] b0_0_p2_f34_box b0_0_p2_f34_tree
      b0_0_p2_f34_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p2_f34_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p2_f34_box
      (by decide +kernel)) (qr_pin2 (b := b0_0_p2_f34_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl2 hh2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qHmLo) (hi := vec6 qHp
      q2 qHmHi qHmHi qH0 qH0) (sup := b0_0_p2_f34_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 4 (by decide) (by decide) (by decide)) hb4 hb5)
        (bnd_of_or (by
          simpa [cOxIdx1, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb4))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true true))] b0_0_pnone_f234_box
      b0_0_pnone_f234_tree b0_0_pnone_f234_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩) (boxOK_of_bool b0_0_pnone_f234_box (by decide +kernel))
        (boxLmOK_of_bool _
      b0_0_pnone_f234_box (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qHmLo) (hi := vec6 qHp qHmHi qHmHi qHmHi qH0
      qH0) (sup := b0_0_pnone_f234_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq
      (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi2 hi3 => by fin_cases i <;> simp at hi1 hi2 hi3 <;> rfl)
      ha2l ha2h ha3l ha3h ha4l ha4h

private theorem band_0011_b0_1 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if false then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h4c : if true then a5 ≤ 2 * h0 else 2 * h0 ≤ a5)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 false true true true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hb0 := bnd_h0_hp h0c ha1h; have hb4 := bnd_hm_h0 ha5l h4c; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_id_band_a56 (cfgZ 2 (vec6 false true true true true false)) 1 2 3 (by decide)
    (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 2 2 a5 a6) (hdom_123 ha1l ha1h ha5l ha5h ha6l
    ha6h) (hlm_123 h0c h4c h5c)
    b0_1_p234_fbase_box b0_1_p234_fbase_tree b0_1_p234_fbase_ok (boxOK_of_bool b0_1_p234_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p234_fbase_box (by decide +kernel)) (fun x hfix
      he1 he2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qH0) (hi := vec6 qHp q2 q2 q2
      qH0 qS8) (sup := b0_1_p234_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2) (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by
      decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide))
      hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true false))] b0_1_p34_f2_box b0_1_p34_f2_tree
      b0_1_p34_f2_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p34_f2_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p34_f2_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2
      qHmLo qH0) (hi := vec6 qHp qHmHi q2 q2 qH0 qS8) (sup := b0_1_p34_f2_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_eq2 he2)
      (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 false true true true true false))] b0_1_p24_f3_box b0_1_p24_f3_tree
      b0_1_p24_f3_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p24_f3_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p24_f3_box
      (by decide +kernel)) (fun x hfix he1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2
      qHmLo qH0) (hi := vec6 qHp q2 qHmHi q2 qH0 qS8) (sup := b0_1_p24_f3_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_2_hm hl2 hh2)
      (bnd_eq2 he3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p23_f4_box b0_1_p23_f4_tree
      b0_1_p23_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p23_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p23_f4_box
      (by decide +kernel)) (fun x hfix he1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2
      qHmLo qH0) (hi := vec6 qHp q2 q2 qHmHi qH0 qS8) (sup := b0_1_p23_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_eq2 he2)
      (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide)) hb4) (bnd_of_eq
      (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 false true true true true false))] b0_1_p4_f23_box b0_1_p4_f23_tree
      b0_1_p4_f23_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p4_f23_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p4_f23_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2
      q2 qHmLo qH0) (hi := vec6 qHp qHmHi qHmHi q2 qH0 qS8) (sup := b0_1_p4_f23_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_eq2 he3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p3_f24_box b0_1_p3_f24_tree
      b0_1_p3_f24_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p3_f24_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p3_f24_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2
      q2 qHmLo qH0) (hi := vec6 qHp qHmHi q2 qHmHi qH0 qS8) (sup := b0_1_p3_f24_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_eq2 he2) (bnd_2_hm hl3 hh3)
      (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p2_f34_box b0_1_p2_f34_tree
      b0_1_p2_f34_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p2_f34_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p2_f34_box
      (by decide +kernel)) (fun x hfix he1 hl2 hh2 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 q2
      q2 qHmLo qH0) (hi := vec6 qHp q2 qHmHi qHmHi qH0 qS8) (sup := b0_1_p2_f34_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1)
      (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4 (by decide) (by decide) (by decide))
      hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 2 (cfgZ 2 (vec6 false true true true true false))] b0_1_pnone_f234_box
      b0_1_pnone_f234_tree b0_1_pnone_f234_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨2, by decide, rfl⟩) (boxOK_of_bool b0_1_pnone_f234_box (by decide +kernel))
        (boxLmOK_of_bool _
      b0_1_pnone_f234_box (by decide +kernel)) (fun x hfix hl1 hh1 hl2 hh2 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qHmLo qH0) (hi := vec6 qHp qHmHi qHmHi qHmHi qH0 qS8)
      (sup := b0_1_pnone_f234_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide)
      (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_2_hm hl2 hh2) (bnd_2_hm hl3 hh3) (bnd_of_eq (hfix 4
      (by decide) (by decide) (by decide)) hb4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi2 hi3 => by fin_cases i <;> simp at hi1 hi2 hi3 <;> rfl)
      ha2l ha2h ha3l ha3h ha4l ha4h

private theorem band_0011_b0_2 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 * hminus ≤ a5) (ha5h : a5 ≤ Real.sqrt 8)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : 2 * h0 ≤ a1) (h4c : 2 * h0 ≤ a5) (h5c : 2 * h0 ≤ a6) :
    yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_0_0_1_1 in
  have hbok := boxOK_of_bool b0_2_box (by decide +kernel)
  have hb02 := restSpec_tree_sound_goal_analytic [] [.rad2Gt2] [] .id b0_2_box b0_2_tree
    (RestTreeGoal [] [.rad2Gt2] []) b0_2_ok
    (fun _ => restBoxDom_of_rat hbok.1 hbok.2.2.1)
    (tBox_pos_of_ge2 hbok.2.2.1)
    (tBox_del_of_wide8001 hbok.1 hbok.2.1 hbok.2.2.1 hbok.2.2.2)
    (fun _ h => by cases h) (fun _ _ h => h) trivial (fun _ _ _ _ hc => by cases hc)
    (vec6 a1 a2 a3 a4 a5 a6)
    (tBox_mem_of_sub (lo := vec6 qH0 q2 q2 q2 qH0 qH0) (hi := vec6 qHp qHmHi qHmHi qHmHi qS8 qS8)
      (sup := b0_2_box) (by decide +kernel)
      (bnd_h0_hp h0c ha1h) (bnd_2_hm ha2l ha2h) (bnd_2_hm ha3l ha3h)
      (bnd_2_hm ha4l ha4h) (bnd_h0_s8 h4c ha5h) (bnd_h0_s8 h5c ha6h))
    (fun _ => hdom_123 ha1l ha1h ha5l ha5h ha6l ha6h (vec6 a1 a2 a3 a4 a5 a6)
      (fun i => by fin_cases i <;> simp [vec6, ha2l, ha2h, ha3l, ha3h, ha4l, ha4h]))
  rcases hb02 with ⟨_, hF, _⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · cases hF
  · simp only [List.mem_singleton] at hcg; subst hcg; exact hcgp
  · cases ho

theorem nliRestZTGIJCF4_0_0_1_1 : bank_ZTGIJCF4_0_0_1_1 := by
  unfold bank_ZTGIJCF4_0_0_1_1 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus → 2 ≤ a4 → a4 ≤ 2 * hminus →
      2 * hminus ≤ a5 → a5 ≤ Real.sqrt 8 → 2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      (a5 ≤ 2 * h0 ∨ 2 * h0 ≤ a6) →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 0 + 0 + 1 + 1) +
        (if 1 + 0 + 0 + 1 + 1 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
        aSpine5 + bSpine5 * dihY a1 a2 a3 a4 a5 a6 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
    intro a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h hord
    have hdone : ∀ (b0 b4 b5 : Bool),
        (0 < restGamma4F (cfgZ 2 (vec6 b0 true true true b4 b5)) (vec6 a1 a2 a3 a4 a5 a6) ∨
          yOfX rad2X a1 a2 a3 a4 a5 a6 > 2) →
        gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 0 + 0 + 1 + 1) +
          (if 1 + 0 + 0 + 1 + 1 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
          aSpine5 + bSpine5 * dihY a1 a2 a3 a4 a5 a6 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
      intro b0 b4 b5 hr; rcases hr with hF | hR
      · rw [cfgZ_eq] at hF; left; norm_num at hF ⊢; linarith
      · exact Or.inr hR
    by_cases ha1 : a1 ≤ 2 * h0
    · by_cases ha5 : a5 ≤ 2 * h0
      · by_cases ha6 : a6 ≤ 2 * h0
        · exact hdone true true true (band_0011_b1_0 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 ha5 ha6)
        · exact hdone true true false (band_0011_b1_1 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 ha5 (le_of_not_ge ha6))
      · have ha6 : 2 * h0 ≤ a6 := hord.elim (fun h => absurd h ha5) id
        exact hdone true false false (band_0011_b1_2 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 (le_of_not_ge ha5) ha6)
    · by_cases ha5 : a5 ≤ 2 * h0
      · by_cases ha6 : a6 ≤ 2 * h0
        · exact hdone false true true (band_0011_b0_0 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h (le_of_not_ge ha1) ha5 ha6)
        · exact hdone false true false (band_0011_b0_1 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h (le_of_not_ge ha1) ha5 (le_of_not_ge ha6))
      · have ha6 : 2 * h0 ≤ a6 := hord.elim (fun h => absurd h ha5) id
        exact Or.inr (band_0011_b0_2 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
          (le_of_not_ge ha1) (le_of_not_ge ha5) ha6)
  by_cases hord : y5 ≤ 2 * h0 ∨ 2 * h0 ≤ y6
  · exact hmain y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h hord
  · push Not at hord
    have hr := hmain y1 y3 y2 y4 y6 y5 h1l h1h h3l h3h h2l h2h h4l h4h h6l h6h h5l h5h (Or.inl
      (le_of_lt hord.2))
    have hinv := v4_perm_invariants cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6)
    have hp : permAct cOxIdx1 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y3 y2 y4 y6 y5 := by
      funext i
      fin_cases i <;> rfl
    rw [hp] at hinv; simp only [vec6] at hinv
    rwa [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr

/-! ## 2. `nliRestZTGIJCF4_1_0_0_1` (per-band helpers + main closure) -/

private theorem band_1001_b1_0 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if true then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if true then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true true true true true)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb2 := bnd_hm_h0 ha3l h2c; have hb5 := bnd_hm_h0 ha6l h5c
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 true true true true true true)) .z2_14_25 cOxIdx2
    (Or.inr ⟨rfl, rfl⟩) 1 4 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b1_0_p245_fbase_box b1_0_p245_fbase_tree b1_0_p245_fbase_ok (boxOK_of_bool b1_0_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qHmLo) (hi := vec6 qH0 q2 qH0
      q2 q2 qH0) (sup := b1_0_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 true true true true true true))] b1_0_p24_f5_box b1_0_p24_f5_tree
      b1_0_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p24_f5_box
      (by decide +kernel)) (qr_pin2 (b := b1_0_p24_f5_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qHmLo) (hi := vec6 qH0 q2
      qH0 q2 qHmHi qH0) (sup := b1_0_p24_f5_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2 hb5)
          (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true))] b1_0_p25_f4_box b1_0_p25_f4_tree
      b1_0_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo
      q2 q2 qHmLo) (hi := vec6 qH0 q2 qH0 qHmHi q2 qH0) (sup := b1_0_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true true))] b1_0_p4_f25_box b1_0_p4_f25_tree
      b1_0_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      qHmLo q2 q2 qHmLo) (hi := vec6 qH0 qHmHi qH0 q2 qHmHi qH0) (sup := b1_0_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true))] b1_0_p2_f45_box b1_0_p2_f45_tree
      b1_0_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_0_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b1_0_p2_f45_box
      (by decide +kernel)) (qr_pin2 (b := b1_0_p2_f45_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qHmLo) (hi := vec6 qH0
      q2 qH0 qHmHi qHmHi qH0) (sup := b1_0_p2_f45_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_of_or (by simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2
      hb5) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true true)), .deriv 1 (cfgZ 2 (vec6 true true true
      true true true))] b1_0_pnone_f245_box b1_0_pnone_f245_tree b1_0_pnone_f245_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨3, by decide, rfl⟩
      · exact Or.inl ⟨1, by decide, rfl⟩) (boxOK_of_bool b1_0_pnone_f245_box (by decide +kernel))
      (boxLmOK_of_bool _
      b1_0_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qHmLo) (hi := vec6 qH0 qHmHi qH0 qHmHi qHmHi
      qH0) (sup := b1_0_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

private theorem band_1001_b1_1 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if true then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true true true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb2 := bnd_hm_h0 ha3l h2c; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_id_band_a56 (cfgZ 2 (vec6 true true true true true false)) 1 4 3 (by decide) (by
    decide) (by decide) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b1_1_p245_fbase_box b1_1_p245_fbase_tree b1_1_p245_fbase_ok (boxOK_of_bool b1_1_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qH0) (hi := vec6 qH0 q2 qH0 q2
      q2 qS8) (sup := b1_1_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false))] b1_1_p45_f2_box b1_1_p45_f2_tree
      b1_1_p45_f2_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p45_f2_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p45_f2_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo
      q2 q2 qH0) (hi := vec6 qH0 qHmHi qH0 q2 q2 qS8) (sup := b1_1_p45_f2_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq
      (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix
      5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 true true true true true false))] b1_1_p24_f5_box b1_1_p24_f5_tree
      b1_1_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p24_f5_box
      (by decide +kernel)) (fun x hfix he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo
      q2 q2 qH0) (hi := vec6 qH0 q2 qH0 q2 qHmHi qS8) (sup := b1_1_p24_f5_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_p25_f4_box b1_1_p25_f4_tree
      b1_1_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo
      q2 q2 qH0) (hi := vec6 qH0 q2 qH0 qHmHi q2 qS8) (sup := b1_1_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false))] b1_1_p4_f25_box b1_1_p4_f25_tree
      b1_1_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      qHmLo q2 q2 qH0) (hi := vec6 qH0 qHmHi qH0 q2 qHmHi qS8) (sup := b1_1_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false)), .deriv 3 (cfgZ 2 (vec6 true true true
      true true false))] b1_1_p5_f24_box b1_1_p5_f24_tree b1_1_p5_f24_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨1, by decide, rfl⟩
      · exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p5_f24_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p5_f24_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      qHmLo q2 q2 qH0) (hi := vec6 qH0 qHmHi qH0 qHmHi q2 qS8) (sup := b1_1_p5_f24_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2)
      (bnd_2_hm hl3 hh3) (bnd_eq2
      he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true true true true false))] b1_1_p2_f45_box b1_1_p2_f45_tree
      b1_1_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_1_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b1_1_p2_f45_box
      (by decide +kernel)) (fun x hfix he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      qHmLo q2 q2 qH0) (hi := vec6 qH0 q2 qH0 qHmHi qHmHi qS8) (sup := b1_1_p2_f45_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1)
      (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true true true true false)), .deriv 3 (cfgZ 2 (vec6 true true true
      true true false))] b1_1_pnone_f245_box b1_1_pnone_f245_tree b1_1_pnone_f245_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨1, by decide, rfl⟩
      · exact Or.inl ⟨3, by decide, rfl⟩) (boxOK_of_bool b1_1_pnone_f245_box (by decide +kernel))
      (boxLmOK_of_bool _
      b1_1_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 qHmLo q2 q2 qH0) (hi := vec6 qH0 qHmHi qH0 qHmHi qHmHi
      qS8) (sup := b1_1_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

private theorem band_1001_b1_2 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if true then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if false then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 true true false true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_hm_h0 ha1l h0c; have hb2 := bnd_h0_s8 h2c ha3h; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 true true false true true false)) .z2_14_25 cOxIdx2
    (Or.inr ⟨rfl, rfl⟩) 1 4 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b1_2_p245_fbase_box b1_2_p245_fbase_tree b1_2_p245_fbase_ok (boxOK_of_bool b1_2_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qH0 q2 q2 qH0) (hi := vec6 qH0 q2 qS8 q2
      q2 qS8) (sup := b1_2_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 true true false true true false))] b1_2_p24_f5_box b1_2_p24_f5_tree
      b1_2_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p24_f5_box
      (by decide +kernel)) (qr_pin2 (b := b1_2_p24_f5_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qH0 q2 q2 qH0) (hi := vec6 qH0 q2 qS8
      q2 qHmHi qS8) (sup := b1_2_p24_f5_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2 hb5)
          (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 true true false true true false))] b1_2_p25_f4_box b1_2_p25_f4_tree
      b1_2_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qH0
      q2 q2 qH0) (hi := vec6 qH0 q2 qS8 qHmHi q2 qS8) (sup := b1_2_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 true true false true true false))] b1_2_p4_f25_box b1_2_p4_f25_tree
      b1_2_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qHmLo q2
      qH0 q2 q2 qH0) (hi := vec6 qH0 qHmHi qS8 q2 qHmHi qS8) (sup := b1_2_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 true true false true true false))] b1_2_p2_f45_box b1_2_p2_f45_tree
      b1_2_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b1_2_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b1_2_p2_f45_box
      (by decide +kernel)) (qr_pin2 (b := b1_2_p2_f45_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qHmLo q2 qH0 q2 q2 qH0) (hi := vec6 qH0 q2
      qS8 qHmHi qHmHi qS8) (sup := b1_2_p2_f45_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_of_or (by simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2
      hb5) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 1 (cfgZ 2 (vec6 true true false true true false))] b1_2_pnone_f245_box
      b1_2_pnone_f245_tree b1_2_pnone_f245_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩) (boxOK_of_bool b1_2_pnone_f245_box (by decide +kernel))
        (boxLmOK_of_bool _
      b1_2_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qHmLo q2 qH0 q2 q2 qH0) (hi := vec6 qH0 qHmHi qS8 qHmHi qHmHi qS8)
      (sup := b1_2_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide)
      (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide))
      hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

private theorem band_1001_b0_0 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if false then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if true then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if true then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 false true true true true true)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_h0_hp h0c ha1h; have hb2 := bnd_hm_h0 ha3l h2c; have hb5 := bnd_hm_h0 ha6l h5c
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 false true true true true true)) .z2_14_25 cOxIdx2
    (Or.inr ⟨rfl, rfl⟩) 1 4 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b0_0_p245_fbase_box b0_0_p245_fbase_tree b0_0_p245_fbase_ok (boxOK_of_bool b0_0_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qHmLo) (hi := vec6 qHp q2 qH0 q2
      q2 qH0) (sup := b0_0_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 false true true true true true))] b0_0_p24_f5_box b0_0_p24_f5_tree
      b0_0_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p24_f5_box
      (by decide +kernel)) (qr_pin2 (b := b0_0_p24_f5_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qHmLo) (hi := vec6 qHp q2
      qH0 q2 qHmHi qH0) (sup := b0_0_p24_f5_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2 hb5)
          (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true true))] b0_0_p25_f4_box b0_0_p25_f4_tree
      b0_0_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo
      q2 q2 qHmLo) (hi := vec6 qHp q2 qH0 qHmHi q2 qH0) (sup := b0_0_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true true))] b0_0_p4_f25_box b0_0_p4_f25_tree
      b0_0_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2
      qHmLo q2 q2 qHmLo) (hi := vec6 qHp qHmHi qH0 q2 qHmHi qH0) (sup := b0_0_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true true))] b0_0_p2_f45_box b0_0_p2_f45_tree
      b0_0_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_0_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b0_0_p2_f45_box
      (by decide +kernel)) (qr_pin2 (b := b0_0_p2_f45_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qHmLo) (hi := vec6 qHp
      q2 qH0 qHmHi qHmHi qH0) (sup := b0_0_p2_f45_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_of_or (by simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2
      hb5) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true true))] b0_0_pnone_f245_box
      b0_0_pnone_f245_tree b0_0_pnone_f245_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩) (boxOK_of_bool b0_0_pnone_f245_box (by decide +kernel))
        (boxLmOK_of_bool _
      b0_0_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qHmLo) (hi := vec6 qHp qHmHi qH0 qHmHi qHmHi
      qH0) (sup := b0_0_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide)
      (by decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

private theorem band_1001_b0_1 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if false then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if true then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 false true true true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_h0_hp h0c ha1h; have hb2 := bnd_hm_h0 ha3l h2c; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_id_band_a56 (cfgZ 2 (vec6 false true true true true false)) 1 4 3 (by decide)
    (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b0_1_p245_fbase_box b0_1_p245_fbase_tree b0_1_p245_fbase_ok (boxOK_of_bool b0_1_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qH0) (hi := vec6 qHp q2 qH0 q2
      q2 qS8) (sup := b0_1_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true false))] b0_1_p45_f2_box b0_1_p45_f2_tree
      b0_1_p45_f2_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p45_f2_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p45_f2_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo
      q2 q2 qH0) (hi := vec6 qHp qHmHi qH0 q2 q2 qS8) (sup := b0_1_p45_f2_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq
      (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix
      5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 false true true true true false))] b0_1_p24_f5_box b0_1_p24_f5_tree
      b0_1_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p24_f5_box
      (by decide +kernel)) (fun x hfix he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo
      q2 q2 qH0) (hi := vec6 qHp q2 qH0 q2 qHmHi qS8) (sup := b0_1_p24_f5_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p25_f4_box b0_1_p25_f4_tree
      b0_1_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo
      q2 q2 qH0) (hi := vec6 qHp q2 qH0 qHmHi q2 qS8) (sup := b0_1_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true true true true false))] b0_1_p4_f25_box b0_1_p4_f25_tree
      b0_1_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2
      qHmLo q2 q2 qH0) (hi := vec6 qHp qHmHi qH0 q2 qHmHi qS8) (sup := b0_1_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p5_f24_box b0_1_p5_f24_tree
      b0_1_p5_f24_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p5_f24_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p5_f24_box
      (by decide +kernel)) (fun x hfix hl1 hh1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2
      qHmLo q2 q2 qH0) (hi := vec6 qHp qHmHi qH0 qHmHi q2 qS8) (sup := b0_1_p5_f24_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2)
      (bnd_2_hm hl3 hh3) (bnd_eq2
      he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_p2_f45_box b0_1_p2_f45_tree
      b0_1_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_1_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b0_1_p2_f45_box
      (by decide +kernel)) (fun x hfix he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2
      qHmLo q2 q2 qH0) (hi := vec6 qHp q2 qH0 qHmHi qHmHi qS8) (sup := b0_1_p2_f45_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1)
      (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true true true true false))] b0_1_pnone_f245_box
      b0_1_pnone_f245_tree b0_1_pnone_f245_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩) (boxOK_of_bool b0_1_pnone_f245_box (by decide +kernel))
        (boxLmOK_of_bool _
      b0_1_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qH0 q2 qHmLo q2 q2 qH0) (hi := vec6 qHp qHmHi qH0 qHmHi qHmHi qS8)
      (sup := b0_1_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide)
      (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide))
      hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

private theorem band_1001_b0_2 {a1 a2 a3 a4 a5 a6 : ℝ}
    (ha1l : 2 * hminus ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 * hminus ≤ a3) (ha3h : a3 ≤ Real.sqrt 8)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 * hminus ≤ a6) (ha6h : a6 ≤ Real.sqrt 8)
    (h0c : if false then a1 ≤ 2 * h0 else 2 * h0 ≤ a1)
    (h2c : if false then a3 ≤ 2 * h0 else 2 * h0 ≤ a3)
    (h5c : if false then a6 ≤ 2 * h0 else 2 * h0 ≤ a6) :
    0 < restGamma4F (cfgZ 2 (vec6 false true false true true false)) (vec6 a1 a2 a3 a4 a5 a6) ∨ yOfX
      rad2X a1 a2 a3 a4 a5 a6 > 2 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_1 in
  have hb0 := bnd_h0_hp h0c ha1h; have hb2 := bnd_h0_s8 h2c ha3h; have hb5 := bnd_h0_s8 h5c ha6h
  exact close_cube3_z2_band_a56 (cfgZ 2 (vec6 false true false true true false)) .z2_14_25 cOxIdx2
    (Or.inr ⟨rfl, rfl⟩) 1 4 3 (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩ (fun i => by
    fin_cases i <;> rfl) ⟨rfl, rfl, rfl⟩ (vec6 a1 2 a3 2 2 a6) (hdom_143 ha1l ha1h ha3l ha3h ha6l
    ha6h) (hlm_143 h0c h2c h5c)
    b0_2_p245_fbase_box b0_2_p245_fbase_tree b0_2_p245_fbase_ok (boxOK_of_bool b0_2_p245_fbase_box
      (by decide +kernel)) (boxLmOK_of_bool _ b0_2_p245_fbase_box (by decide +kernel)) (fun x hfix
      he1 he4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qH0 q2 q2 qH0) (hi := vec6 qHp q2 qS8 q2 q2
      qS8) (sup := b0_2_p245_fbase_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by
      decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by
      decide)) hb2) (bnd_eq2 he3) (bnd_eq2 he4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    [.deriv 4 (cfgZ 2 (vec6 false true false true true false))] b0_2_p24_f5_box b0_2_p24_f5_tree
      b0_2_p24_f5_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨4, by decide, rfl⟩)
      (boxOK_of_bool b0_2_p24_f5_box (by decide +kernel)) (boxLmOK_of_bool _ b0_2_p24_f5_box
      (by decide +kernel)) (qr_pin2 (b := b0_2_p24_f5_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qH0 q2 q2 qH0) (hi := vec6 qHp q2 qS8 q2
      qHmHi qS8) (sup := b0_2_p24_f5_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2 hb5)
          (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 3 (cfgZ 2 (vec6 false true false true true false))] b0_2_p25_f4_box b0_2_p25_f4_tree
      b0_2_p25_f4_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_2_p25_f4_box (by decide +kernel)) (boxLmOK_of_bool _ b0_2_p25_f4_box
      (by decide +kernel)) (fun x hfix he1 he4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qH0 q2
      q2 qH0) (hi := vec6 qHp q2 qS8 qHmHi q2 qS8) (sup := b0_2_p25_f4_box) (by decide +kernel)
      (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0) (bnd_eq2 he1) (bnd_of_eq (hfix 2
      (by decide) (by decide) (by decide)) hb2) (bnd_2_hm hl3 hh3) (bnd_eq2 he4) (bnd_of_eq (hfix 5
      (by decide) (by decide) (by decide)) hb5))
    [.deriv 1 (cfgZ 2 (vec6 false true false true true false))] b0_2_p4_f25_box b0_2_p4_f25_tree
      b0_2_p4_f25_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨1, by decide, rfl⟩)
      (boxOK_of_bool b0_2_p4_f25_box (by decide +kernel)) (boxLmOK_of_bool _ b0_2_p4_f25_box
      (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 he3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qH0
      q2 q2 qH0) (hi := vec6 qHp qHmHi qS8 q2 qHmHi qS8) (sup := b0_2_p4_f25_box)
      (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide) (by decide)) hb0)
      (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide)) hb2) (bnd_eq2 he3)
      (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by decide)) hb5))
    [.deriv 3 (cfgZ 2 (vec6 false true false true true false))] b0_2_p2_f45_box b0_2_p2_f45_tree
      b0_2_p2_f45_ok (by
        intro s hs
        simp only [List.mem_singleton] at hs
        subst hs
        exact Or.inl ⟨3, by decide, rfl⟩)
      (boxOK_of_bool b0_2_p2_f45_box (by decide +kernel)) (boxLmOK_of_bool _ b0_2_p2_f45_box
      (by decide +kernel)) (qr_pin2 (b := b0_2_p2_f45_box) (k := 1) (by decide +kernel)) (fun x hfix
      he1 hl4 hh4 hl3 hh3 => tBox_mem_of_sub (lo := vec6 qH0 q2 qH0 q2 q2 qH0) (hi := vec6 qHp q2
      qS8 qHmHi qHmHi qS8) (sup := b0_2_p2_f45_box) (by decide +kernel)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 0 (by decide) (by decide) (by decide)) hb0 hb0)
          (bnd_eq2 he1)
      (bnd_of_or (by simpa [cOxIdx2, vec6] using hfix 2 (by decide) (by decide) (by decide)) hb2
      hb5) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4)
        (bnd_of_or (by
          simpa [cOxIdx2, vec6] using hfix 5 (by decide) (by decide) (by decide)) hb5 hb2))
    [.deriv 1 (cfgZ 2 (vec6 false true false true true false)), .deriv 3 (cfgZ 2 (vec6 false true
      false true true false))] b0_2_pnone_f245_box b0_2_pnone_f245_tree b0_2_pnone_f245_ok (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨1, by decide, rfl⟩
      · exact Or.inl ⟨3, by decide, rfl⟩) (boxOK_of_bool b0_2_pnone_f245_box (by decide +kernel))
      (boxLmOK_of_bool _
      b0_2_pnone_f245_box (by decide +kernel)) (fun x hfix hl1 hh1 hl4 hh4 hl3 hh3 =>
      tBox_mem_of_sub (lo := vec6 qH0 q2 qH0 q2 q2 qH0) (hi := vec6 qHp qHmHi qS8 qHmHi qHmHi qS8)
      (sup := b0_2_pnone_f245_box) (by decide +kernel) (bnd_of_eq (hfix 0 (by decide) (by decide)
      (by decide)) hb0) (bnd_2_hm hl1 hh1) (bnd_of_eq (hfix 2 (by decide) (by decide) (by decide))
      hb2) (bnd_2_hm hl3 hh3) (bnd_2_hm hl4 hh4) (bnd_of_eq (hfix 5 (by decide) (by decide) (by
      decide)) hb5))
    (vec6 a1 a2 a3 a4 a5 a6) (fun i hi1 hi4 hi3 => by fin_cases i <;> simp at hi1 hi4 hi3 <;> rfl)
      ha2l ha2h ha5l ha5h ha4l ha4h

theorem nliRestZTGIJCF4_1_0_0_1 : bank_ZTGIJCF4_1_0_0_1 := by
  unfold bank_ZTGIJCF4_1_0_0_1 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 * hminus ≤ a3 → a3 ≤ Real.sqrt 8 →
      2 ≤ a4 → a4 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus →
      2 * hminus ≤ a6 → a6 ≤ Real.sqrt 8 →
      (a3 ≤ 2 * h0 ∨ 2 * h0 ≤ a6) →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 0 + 0 + 1) +
        (if 1 + 1 + 0 + 0 + 1 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
        aSpine5 + bSpine5 * dihY a1 a2 a3 a4 a5 a6 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
    intro a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h hord
    have hdone : ∀ (b0 b2 b5 : Bool),
        (0 < restGamma4F (cfgZ 2 (vec6 b0 true b2 true true b5)) (vec6 a1 a2 a3 a4 a5 a6) ∨
          yOfX rad2X a1 a2 a3 a4 a5 a6 > 2) →
        gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 0 + 0 + 1) +
          (if 1 + 1 + 0 + 0 + 1 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
          aSpine5 + bSpine5 * dihY a1 a2 a3 a4 a5 a6 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
      intro b0 b2 b5 hr; rcases hr with hF | hR
      · rw [cfgZ_eq] at hF; left; norm_num at hF ⊢; linarith
      · exact Or.inr hR
    by_cases ha1 : a1 ≤ 2 * h0
    · by_cases ha3 : a3 ≤ 2 * h0
      · by_cases ha6 : a6 ≤ 2 * h0
        · exact hdone true true true (band_1001_b1_0 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 ha3 ha6)
        · exact hdone true true false (band_1001_b1_1 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 ha3 (le_of_not_ge ha6))
      · have ha6 : 2 * h0 ≤ a6 := hord.elim (fun h => absurd h ha3) id
        exact hdone true false false (band_1001_b1_2 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h ha1 (le_of_not_ge ha3) ha6)
    · by_cases ha3 : a3 ≤ 2 * h0
      · by_cases ha6 : a6 ≤ 2 * h0
        · exact hdone false true true (band_1001_b0_0 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h (le_of_not_ge ha1) ha3 ha6)
        · exact hdone false true false (band_1001_b0_1 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h (le_of_not_ge ha1) ha3 (le_of_not_ge ha6))
      · have ha6 : 2 * h0 ≤ a6 := hord.elim (fun h => absurd h ha3) id
        exact hdone false false false (band_1001_b0_2 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l
          ha5h ha6l ha6h (le_of_not_ge ha1) (le_of_not_ge ha3) ha6)
  by_cases hord : y3 ≤ 2 * h0 ∨ 2 * h0 ≤ y6
  · exact hmain y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h hord
  · push Not at hord
    have hr := hmain y1 y5 y6 y4 y2 y3 h1l h1h h5l h5h h6l h6h h4l h4h h2l h2h h3l h3h (Or.inl
      (le_of_lt hord.2))
    have hinv := v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 y5 y6)
    have hp : permAct cOxIdx2 (vec6 y1 y2 y3 y4 y5 y6) = vec6 y1 y5 y6 y4 y2 y3 := by
      funext i
      fin_cases i <;> rfl
    rw [hp] at hinv; simp only [vec6] at hinv
    rwa [hinv.2.1, hinv.2.2.1, hinv.2.2.2.1] at hr

end Kepler.Nli.RestCompact.CloseW0C2
