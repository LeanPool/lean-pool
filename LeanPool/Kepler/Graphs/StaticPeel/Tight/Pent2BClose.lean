/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Graphs.StaticPeel.Tight.Pent2BCert
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Tagged
public import LeanPool.Kepler.Nli.Engines.LpCompact.AnalyticLpSound

/-!
# Pent2BClose

Kepler.Text.Tame.Tight.Pent2BClose — Replaces `ineq93` (`7931207804`) + `ineq75`
(`181212899 1`) inside `pent_base_of_2B` using 4 coarse-margin joint
`taum + a_k * dih1` certificates from `Pent2BCert` (via existing `Flat56Bridge`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section


namespace Kepler.Text.Tame.Tight.Pent2BClose

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY
  boxValidB boxSplitLeft boxSplitRight dihYPerm dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound hiding qrToQ
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.CloseW1
open Kepler.Text.Tame.Tight.Pent2BCert
open Filter
open scoped Topology BigOperators

private theorem siMem_eq_r {I : SI} {x y : ℝ} (h : siMem I x) (hxy : x = y) : siMem I y := hxy ▸ h

private theorem s8_le_hi : sqrt8 ≤ (2828427124747 / 1000000000000 : ℝ) := by
  unfold sqrt8; rw [Real.sqrt_le_left (by norm_num)]; norm_num

private theorem s8_ge_252 : (63 / 25 : ℝ) ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private theorem quad_concave_pos {a b c l u x : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hu : x ≤ u)
    (h1 : 0 < a * l ^ 2 + b * l + c) (h2 : 0 < a * u ^ 2 + b * u + c) :
    0 < a * x ^ 2 + b * x + c := by
  by_cases hlu : l = u
  · subst hlu; have hx : x = l := le_antisymm hu hl; subst hx; exact h1
  · have hpos : 0 < u - l := sub_pos.mpr (lt_of_le_of_ne (le_trans hl hu) hlu)
    have h1' : 0 ≤ u - x := sub_nonneg.mpr hu
    have h2' : 0 ≤ x - l := sub_nonneg.mpr hl
    have hid : (u - l) * (a * x ^ 2 + b * x + c) =
        (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) +
        (-a) * (u - l) * (u - x) * (x - l) := by ring
    have hterm1 : 0 < (u - x) * (a * l ^ 2 + b * l + c) + (x - l) * (a * u ^ 2 + b * u + c) := by
      rcases eq_or_lt_of_le h1' with hux | hux
      · have hxl : 0 < x - l := by linarith only [hpos, hux]
        have h10 : (u - x) * (a * l ^ 2 + b * l + c) = 0 := by rw [← hux, zero_mul]
        rw [h10, zero_add]; exact mul_pos hxl h2
      · exact add_pos_of_pos_of_nonneg (mul_pos hux h1) (mul_nonneg h2' (le_of_lt h2))
    have hterm2 : 0 ≤ (-a) * (u - l) * (u - x) * (x - l) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha]) (le_of_lt hpos)) h1') h2'
    exact pos_of_mul_pos_right (by linarith only [hid, hterm1, hterm2]) (le_of_lt hpos)

private def deltaXInt2B (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def chk64Corners2B : Bool :=
  let s := ([40000, 63504] : List Int)
  let d := ([63504, 80001] : List Int)
  s.all fun x1 => s.all fun x2 => s.all fun x3 =>
    d.all fun x4 => d.all fun x5 => s.all fun x6 =>
      decide (0 < deltaXInt2B x1 x2 x3 x4 x5 x6)

private theorem chk64Corners2B_true : chk64Corners2B = true := by decide

private theorem deltaX_pos_2B_box {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504) (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504)
    (h4 : 6.3504 ≤ x4 ∧ x4 ≤ 8.0001) (h5 : 6.3504 ≤ x5 ∧ x5 ≤ 8.0001) (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hall : ∀ a ∈ ([40000, 63504] : List Int), ∀ b ∈ ([40000, 63504] : List Int),
      ∀ c ∈ ([40000, 63504] : List Int), ∀ d ∈ ([63504, 80001] : List Int),
      ∀ e ∈ ([63504, 80001] : List Int), ∀ f ∈ ([40000, 63504] : List Int),
      0 < deltaXInt2B a b c d e f := by
    simpa [chk64Corners2B, List.all_eq_true, decide_eq_true_eq] using chk64Corners2B_true
  have hcor : ∀ a ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX a b c d e f := by
    have hs4 : (4 : ℝ) = ((40000 : Int) : ℝ) / 10000 := by norm_num
    have hs6 : (6.3504 : ℝ) = ((63504 : Int) : ℝ) / 10000 := by norm_num
    have hs8 : (8.0001 : ℝ) = ((80001 : Int) : ℝ) / 10000 := by norm_num
    have hcast : ∀ a b c d e f : Int, 0 < deltaXInt2B a b c d e f →
        0 < deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
          ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) / 10000) := by
      intro a b c d e f hpos
      have hid : deltaX ((a : ℝ) / 10000) ((b : ℝ) / 10000) ((c : ℝ) / 10000)
          ((d : ℝ) / 10000) ((e : ℝ) / 10000) ((f : ℝ) / 10000) =
          ((deltaXInt2B a b c d e f : Int) : ℝ) / 10000 ^ 3 := by
        unfold deltaX deltaXInt2B; push_cast; ring
      rw [hid]; exact div_pos (Int.cast_pos.mpr hpos) (by positivity)
    rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) d (rfl | rfl) e (rfl | rfl) f (rfl | rfl) <;>
      simp only [hs4, hs6, hs8] <;>
      exact hcast _ _ _ _ _ _ (hall _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp) _
        (by simp))
  have s1 : ∀ b ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 b c d e f := by
    intro b hb c hc d hd e he f hf
    have hd_pos : 0 ≤ d := by rcases hd with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX z b c d e f = (-d) * z ^ 2 +
        (d * (b + c - d + e + f) + b * e + c * f - c * e - b * f) * z +
        (b * e * (-b + c + d - e + f) + c * f * (b - c + d + e - f) - b * c * d - d * e * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x1]; exact quad_concave_pos (by linarith) h1.1 h1.2
      (by rw [← hq]; exact hcor 4 (Or.inl rfl) b hb c hc d hd e he f hf)
      (by rw [← hq]; exact hcor 6.3504 (Or.inr rfl) b hb c hc d hd e he f hf)
  have s2 : ∀ c ∈ ({4, (6.3504 : ℝ)} : Set ℝ), ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX x1 x2 c d e f := by
    intro c hc d hd e he f hf
    have he_pos : 0 ≤ e := by rcases he with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX x1 z c d e f = (-e) * z ^ 2 +
        (x1 * d + e * (x1 + c + d - e + f) + c * f - c * d - x1 * f) * z +
        (x1 * d * (-x1 + c - d + e + f) + c * f * (x1 - c + d + e - f) - x1 * c * e - d * e * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x2]; exact quad_concave_pos (by linarith) h2.1 h2.2
      (by rw [← hq]; exact s1 4 (Or.inl rfl) c hc d hd e he f hf)
      (by rw [← hq]; exact s1 6.3504 (Or.inr rfl) c hc d hd e he f hf)
  have s3 : ∀ d ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ),
      ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 x3 d e f := by
    intro d hd e he f hf
    have hf_pos : 0 ≤ f := by rcases hf with rfl | rfl <;> norm_num
    have hq : ∀ z, deltaX x1 x2 z d e f = (-f) * z ^ 2 +
        (x1 * d + x2 * e + f * (x1 + x2 + d + e - f) - x2 * d - x1 * e) * z +
        (x1 * d * (-x1 + x2 - d + e + f) + x2 * e * (x1 - x2 + d - e + f) - x1 * x2 * f - d * e * f)
          :=
      fun z => by unfold deltaX; ring
    rw [hq x3]; exact quad_concave_pos (by linarith) h3.1 h3.2
      (by rw [← hq]; exact s2 4 (Or.inl rfl) d hd e he f hf)
      (by rw [← hq]; exact s2 6.3504 (Or.inr rfl) d hd e he f hf)
  have s4 : ∀ e ∈ ({(6.3504 : ℝ), 8.0001} : Set ℝ), ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ),
      0 < deltaX x1 x2 x3 x4 e f := by
    intro e he f hf
    have hq : ∀ z, deltaX x1 x2 x3 z e f = (-x1) * z ^ 2 +
        (x1 * (-x1 + x2 + x3 + e + f) + x2 * e + x3 * f - x2 * x3 - e * f) * z +
        (x2 * e * (x1 - x2 + x3 - e + f) + x3 * f * (x1 + x2 - x3 + e - f) - x1 * x3 * e - x1 * x2 *
          f) :=
      fun z => by unfold deltaX; ring
    rw [hq x4]; exact quad_concave_pos (by linarith) h4.1 h4.2
      (by rw [← hq]; exact s3 6.3504 (Or.inl rfl) e he f hf)
      (by rw [← hq]; exact s3 8.0001 (Or.inr rfl) e he f hf)
  have s5 : ∀ f ∈ ({4, (6.3504 : ℝ)} : Set ℝ), 0 < deltaX x1 x2 x3 x4 x5 f := by
    intro f hf
    have hq : ∀ z, deltaX x1 x2 x3 x4 z f = (-x2) * z ^ 2 +
        (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + f) + x3 * f - x1 * x3 - x4 * f) * z +
        (x1 * x4 * (-x1 + x2 + x3 - x4 + f) + x3 * f * (x1 + x2 - x3 + x4 - f) - x2 * x3 * x4 - x1 *
          x2 * f) :=
      fun z => by unfold deltaX; ring
    rw [hq x5]; exact quad_concave_pos (by linarith) h5.1 h5.2
      (by rw [← hq]; exact s4 6.3504 (Or.inl rfl) f hf)
      (by rw [← hq]; exact s4 8.0001 (Or.inr rfl) f hf)
  have hq : ∀ z, deltaX x1 x2 x3 x4 x5 z = (-x3) * z ^ 2 +
      (x1 * x4 + x2 * x5 + x3 * (x1 + x2 - x3 + x4 + x5) - x1 * x2 - x4 * x5) * z +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5) - x2 * x3 * x4 - x1
        * x3 * x5) :=
    fun z => by unfold deltaX; ring
  rw [hq x6]; exact quad_concave_pos (by linarith) h6.1 h6.2
    (by rw [← hq]; exact s5 4 (Or.inl rfl))
    (by rw [← hq]; exact s5 6.3504 (Or.inr rfl))

private theorem upsX_pos_tri_2B {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem geom_of_2B {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 y3 y4 y5 ∧
    0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) ∧
    0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) ∧
    0 < upsX (y0 * y0) (y2 * y2) (y4 * y4) ∧
    0 < twoEulerAY y0 y1 y2 y3 y4 y5 := by
  have sq_s : ∀ {z : ℝ}, 2 ≤ z ∧ z ≤ 63 / 25 → 4 ≤ z * z ∧ z * z ≤ 6.3504 := fun h =>
    ⟨le_trans (by norm_num) (mul_self_le_mul_self (by norm_num) h.1),
     le_trans (mul_self_le_mul_self (by linarith only [h.1]) h.2) (by norm_num)⟩
  have sq_d : ∀ {z : ℝ}, 63 / 25 ≤ z ∧ z ≤ 2828427124747 / 1000000000000 → 6.3504 ≤ z * z ∧ z * z ≤
    8.0001 := fun h =>
    ⟨le_trans (by norm_num) (mul_self_le_mul_self (by norm_num) h.1),
     le_trans (mul_self_le_mul_self (by linarith only [h.1]) h.2) (by norm_num)⟩
  have h0s := sq_s h0; have h1s := sq_s h1; have h2s := sq_s h2
  have h3s := sq_d h3; have h4s := sq_d h4; have h5s := sq_s h5
  have hd : 0 < deltaY y0 y1 y2 y3 y4 y5 := by
    unfold deltaY
    exact deltaX_pos_2B_box h0s h1s h2s h3s h4s h5s
  have hu1 : 0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) :=
    upsX_pos_tri_2B (by linarith only [h0.1]) (by linarith only [h1.1]) (by linarith only [h5.1])
      (by linarith only [h0.1, h1.1, h5.2]) (by linarith only [h0.2, h1.1, h5.1]) (by linarith only
        [h0.1, h1.2, h5.1])
  have hu2 : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
    upsX_pos_tri_2B (by linarith only [h1.1]) (by linarith only [h2.1]) (by linarith only [h3.1])
      (by linarith only [h1.1, h2.1, h3.2]) (by linarith only [h1.2, h2.1, h3.1]) (by linarith only
        [h1.1, h2.2, h3.1])
  have hu3 : 0 < upsX (y0 * y0) (y2 * y2) (y4 * y4) :=
    upsX_pos_tri_2B (by linarith only [h0.1]) (by linarith only [h2.1]) (by linarith only [h4.1])
      (by linarith only [h0.1, h2.1, h4.2]) (by linarith only [h0.2, h2.1, h4.1]) (by linarith only
        [h0.1, h2.2, h4.1])
  have hea : 0 < twoEulerAY y0 y1 y2 y3 y4 y5 := by
    unfold twoEulerAY
    have hp0 : -(y0 * (1 / 1000)) ≤ y0 * (y1 * y1 + y2 * y2 - y3 * y3) := by
      have hm := mul_le_mul_of_nonneg_left (show -(1 / 1000 : ℝ) ≤ y1 * y1 + y2 * y2 - y3 * y3 by
        linarith only [h1s.1, h2s.1, h3s.2]) (by linarith only [h0.1] : (0 : ℝ) ≤ y0)
      linarith only [hm]
    have hp1 : -(y1 * (1 / 1000)) ≤ y1 * (y0 * y0 + y2 * y2 - y4 * y4) := by
      have hm := mul_le_mul_of_nonneg_left (show -(1 / 1000 : ℝ) ≤ y0 * y0 + y2 * y2 - y4 * y4 by
        linarith only [h0s.1, h2s.1, h4s.2]) (by linarith only [h1.1] : (0 : ℝ) ≤ y1)
      linarith only [hm]
    have hp2 : 0 ≤ y2 * (y0 * y0 + y1 * y1 - y5 * y5) :=
      mul_nonneg (by linarith only [h2.1]) (by linarith only [h0s.1, h1s.1, h5s.2])
    have h01p : 4 ≤ y0 * y1 := le_trans (by norm_num) (mul_le_mul h0.1 h1.1 (by norm_num) (by
      linarith only [h0.1]))
    have hprod : 16 ≤ 2 * y0 * y1 * y2 := by
      have hm := mul_le_mul h01p h2.1 (by norm_num) (by linarith only [h01p])
      linarith only [hm]
    linarith only [hp0, hp1, hp2, hprod, h0.2, h1.2]
  exact ⟨hd, hu1, hu2, hu3, hea⟩

private theorem qr2_val : (qrToQ (⟨2, 0⟩ : QR) : ℝ) = 2 := by norm_num [qrToQ_def]
private theorem qr252_val : (qrToQ (⟨63, 24⟩ : QR) : ℝ) = 63 / 25 := by norm_num [qrToQ_def]
private theorem qrS8_val : (qrToQ (⟨2828427124747, 999999999999⟩ : QR) : ℝ) = 2828427124747 /
  1000000000000 := by norm_num [qrToQ_def]
private theorem qr107_val : (qrToQ aB1 : ℝ) = 107 / 250 := by simp only [aB1, qrToQ_def]; norm_num
private theorem qr143_val : (qrToQ aB2 : ℝ) = 143 / 500 := by simp only [aB2, qrToQ_def]; norm_num
private theorem qr313_val : (qrToQ aB3 : ℝ) = 313 / 500 := by simp only [aB3, qrToQ_def]; norm_num
private theorem qr39_val : (qrToQ aB4 : ℝ) = 39 / 250 := by simp only [aB4, qrToQ_def]; norm_num

private theorem box_mem_2B {b : CBox6} (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hb : (b = boxFull ∨ b = boxPin3 ∨ b = boxPin35 ∨ b = boxPin345)) :
    (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
    (63 / 25 ≤ x 3 ∧ x 3 ≤ 2828427124747 / 1000000000000) ∧
    (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧
    (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  have hi := fun i : Fin 6 => hx i
  have h252_8 : (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := by norm_num
  have h2_252 : (2 : ℝ) ≤ 63 / 25 := by norm_num
  rcases hb with rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hi 0; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr2_val,
      qr252_val] at h; exact h
    · have h := hi 1; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr2_val,
      qr252_val] at h; exact h
    · have h := hi 2; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr2_val,
      qr252_val] at h; exact h
    · have h := hi 3; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr252_val,
      qrS8_val] at h
      exact ⟨h.1, le_trans h.2 (by first | exact le_rfl | exact h252_8)⟩
    · have h := hi 4; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr252_val,
      qrS8_val] at h
      exact ⟨h.1, le_trans h.2 (by first | exact le_rfl | exact h252_8)⟩
    · have h := hi 5; simp only [boxFull, boxPin3, boxPin35, boxPin345, tBox, vec6, qr2_val,
      qr252_val] at h
      exact ⟨h.1, le_trans h.2 (by first | exact le_rfl | exact h2_252)⟩

private theorem pin_y3 {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 0 false aDih] none [] boxFull
      t = true) :
    taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 ≤
      taum y0 y1 y2 y3 y4 y5 + aR * dihY y0 y1 y2 y3 y4 y5 := by
  have hpos := cleanDeriv_pos_of_treeOK 0 false aDih none boxFull [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inl rfl)
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have hmono : MonotoneOn (fun c => taum y0 y1 y2 c y4 y5 + aR * dihY y0 y1 y2 c y4 y5)
      (Set.Icc (63 / 25) (2828427124747 / 1000000000000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by
        linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 hc h4 h5).1 (geom_of_2B h0 h1 h2 hc h4
          h5).2.2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by
        linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 (interior_subset hc) h4 h5).1 (geom_of_2B h0 h1 h2 (interior_subset hc)
          h4 h5).2.2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, _, hu2, _, _⟩ := geom_of_2B h0 h1 h2 hcI h4 h5
    rw [(taumCombo_hasDerivAt_y4_M aR y0 y1 y2 c y4 y5 (by linarith) (by linarith) (by linarith) (by
      linarith [hcI.1]) hd hu2).deriv]
    have hmem : (tBox boxFull).mem (vec6 y0 y1 y2 c y4 y5) := fun i => by
      match i with
      | 0 => simp only [boxFull, tBox, vec6, qr2_val, qr252_val]; exact h0
      | 1 => simp only [boxFull, tBox, vec6, qr2_val, qr252_val]; exact h1
      | 2 => simp only [boxFull, tBox, vec6, qr2_val, qr252_val]; exact h2
      | 3 => simp only [boxFull, tBox, vec6, qr252_val, qrS8_val]; exact hcI
      | 4 => simp only [boxFull, tBox, vec6, qr252_val, qrS8_val]; exact h4
      | 5 => simp only [boxFull, tBox, vec6, qr2_val, qr252_val]; exact h5
    have hnp := hpos (vec6 y0 y1 y2 c y4 y5) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hnp
    dsimp only [Fin.val_zero] at hnp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    rw [num1_eq_32_mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 (ne_of_gt hy0p)
      (ne_of_gt hy1p) (ne_of_gt hy2p)] at hnp
    have hden_n : 0 < y0 * (y1 * y1 * y1) * (y2 * y2 * y2) := by positivity
    have hM : 0 < mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 := by
      have h1' : 0 < 32 * mPolyCore (rho y0 + aR) (rho y1) (rho y2) y0 y1 y2 c y4 y5 :=
        (div_pos_iff_of_pos_right hden_n).mp hnp
      linarith
    have hsd : 0 < Real.sqrt (deltaY y0 y1 y2 c y4 y5) := Real.sqrt_pos.mpr hd
    have hcpos : 0 < c := by linarith [hcI.1]
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h3 h3.1

private theorem taumCombo_hasDerivAt_y5_M (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 q y6 + a * dihY y1 y2 y3 y4 q y6)
      (y5 * mPolyCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4 /
        (y3 * y1 * upsX (y3 * y3) (y1 * y1) (y5 * y5) * Real.sqrt (deltaY y2 y3 y1 y5 y6 y4))) y5 :=
          by
  have hbase := taumCombo_hasDerivAt_y5 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy5 hd hu5
  refine hbase.congr_deriv ?_
  have hnum := num1_eq_32_mPolyCore (rho y2) (rho y3) (rho y1 + a) y2 y3 y1 y5 y6 y4
    (ne_of_gt hy2) (ne_of_gt hy3) (ne_of_gt hy1)
  have hu5' : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
    unfold upsX
    ring
  have hd' : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hx1 : xrr y1 y3 y5 = xrr y3 y1 y5 := by unfold xrr; ring
  have hx2 : xrr y1 y2 y6 = xrr y2 y1 y6 := by unfold xrr; ring
  have hxrr_u : xrr y3 y1 y5 * (16 - xrr y3 y1 y5) =
      16 * upsX (y3 * y3) (y1 * y1) (y5 * y5) / ((y3 * y3) * (y1 * y1)) := by
    unfold xrr upsX; field_simp [ne_of_gt hy1, ne_of_gt hy3]; ring
  have hdx : deltaX 4 4 4 (xrr y3 y1 y5) (xrr y2 y1 y6) (xrr y2 y3 y4) =
      (8 / (y2 * y3 * y1)) ^ 2 * deltaY y2 y3 y1 y5 y6 y4 := by
    rw [delta_x_xrr_p22 y2 y3 y1 y5 y6 y4 (ne_of_gt hy2) (ne_of_gt hy3) (ne_of_gt hy1)]
    field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3]; ring
  have hsd : Real.sqrt (deltaX 4 4 4 (xrr y3 y1 y5) (xrr y2 y1 y6) (xrr y2 y3 y4)) =
      (8 / (y2 * y3 * y1)) * Real.sqrt (deltaY y2 y3 y1 y5 y6 y4) := by
    rw [hdx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsD : Real.sqrt (deltaY y2 y3 y1 y5 y6 y4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by rwa [hd']))
  have hu5ne : upsX (y3 * y3) (y1 * y1) (y5 * y5) ≠ 0 := ne_of_gt (by rwa [hu5'])
  rw [hx1, hx2, hnum, mul_assoc (2 : ℝ) (xrr y3 y1 y5) (16 - xrr y3 y1 y5), hxrr_u, hsd]
  field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3, hu5ne, hsD]
  ring

private theorem taumCombo_hasDerivAt_y6_M (a y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy6 : 0 < y6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu6 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    HasDerivAt (fun q => taum y1 y2 y3 y4 y5 q + a * dihY y1 y2 y3 y4 y5 q)
      (y6 * mPolyCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5 /
        (y1 * y2 * upsX (y1 * y1) (y2 * y2) (y6 * y6) * Real.sqrt (deltaY y3 y1 y2 y6 y4 y5))) y6 :=
          by
  have hbase := taumCombo_hasDerivAt_y6 a y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy6 hd hu6
  refine hbase.congr_deriv ?_
  have hnum := num1_eq_32_mPolyCore (rho y3) (rho y1 + a) (rho y2) y3 y1 y2 y6 y4 y5
    (ne_of_gt hy3) (ne_of_gt hy1) (ne_of_gt hy2)
  have hd' : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hx1 : xrr y2 y3 y4 = xrr y3 y2 y4 := by unfold xrr; ring
  have hx2 : xrr y1 y3 y5 = xrr y3 y1 y5 := by unfold xrr; ring
  have hxrr_u : xrr y1 y2 y6 * (16 - xrr y1 y2 y6) =
      16 * upsX (y1 * y1) (y2 * y2) (y6 * y6) / ((y1 * y1) * (y2 * y2)) := by
    unfold xrr upsX; field_simp [ne_of_gt hy1, ne_of_gt hy2]; ring
  have hdx : deltaX 4 4 4 (xrr y1 y2 y6) (xrr y3 y2 y4) (xrr y3 y1 y5) =
      (8 / (y3 * y1 * y2)) ^ 2 * deltaY y3 y1 y2 y6 y4 y5 := by
    rw [delta_x_xrr_p22 y3 y1 y2 y6 y4 y5 (ne_of_gt hy3) (ne_of_gt hy1) (ne_of_gt hy2)]
    field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3]; ring
  have hsd : Real.sqrt (deltaX 4 4 4 (xrr y1 y2 y6) (xrr y3 y2 y4) (xrr y3 y1 y5)) =
      (8 / (y3 * y1 * y2)) * Real.sqrt (deltaY y3 y1 y2 y6 y4 y5) := by
    rw [hdx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsD : Real.sqrt (deltaY y3 y1 y2 y6 y4 y5) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by rwa [hd']))
  have hu6ne : upsX (y1 * y1) (y2 * y2) (y6 * y6) ≠ 0 := ne_of_gt hu6
  rw [hx1, hx2, hnum, mul_assoc (2 : ℝ) (xrr y1 y2 y6) (16 - xrr y1 y2 y6), hxrr_u, hsd]
  field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hy3, hu6ne, hsD]
  ring

/-! ### Soundness for Local Analytic `SJet56` Evaluators (`checkTree2B`) -/

private theorem checkLeaf2B_sound
    {ev : Nat → List QR → SBox56 → Option AJ} {root cur : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hev : ∀ sig sq b out, (∀ x, (tBox b).mem x → (tBox root).mem x) →
      boxValidB b.lo b.hi = true → ev sig sq (mkSBox56 b) = some out → AEncl b F out)
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (leaf : LpTreeL2Plus) (hchk : checkLeaf2B ev cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLeaf2B at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : ev tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        exact sSlackOk56_pos (mkSBox56_ok hv) (hev tags sqrts cur out hsub hv ho).toSActiveEncl hchk
  | quad tags sqrts =>
    unfold checkLeaf2B at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : ev tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        exact sCheckQuadCert56_pos hv (hev tags sqrts cur out hsub hv ho).toSActiveEncl hchk
  | _ => unfold checkLeaf2B at hchk; cases hchk

private theorem checkTree2B_sound
    {ev : Nat → List QR → SBox56 → Option AJ} {root : CBox6} {F : (Fin 6 → ℝ) → ℝ}
    (hev : ∀ sig sq b out, (∀ x, (tBox b).mem x → (tBox root).mem x) →
      boxValidB b.lo b.hi = true → ev sig sq (mkSBox56 b) = some out → AEncl b F out) :
    ∀ (tree : LpTreeL2Plus) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkTree2B ev cur tree = true →
      ∀ x, (tBox cur).mem x → 0 < F x := by
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro cur hsub hchk; exact checkLeaf2B_sound hev hsub _ hchk
  | quad tags sqrts =>
    intro cur hsub hchk; exact checkLeaf2B_sound hev hsub _ hchk
  | bisect dim cut l r ihl ihr =>
    intro cur hsub hchk x hx
    unfold checkTree2B at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hlo_c, hc_hi⟩, hl⟩, hr⟩
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp hlo_c
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · exact ihl (boxSplitLeft cur dim cut) (fun y hy => hsub y (fun i => by
        have hi := hy i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitLeft, tBox] at hi ⊢; simp only [↓reduceIte] at hi
          exact ⟨hi.1, le_trans hi.2 hc_hiR⟩
        · dsimp only [boxSplitLeft, tBox] at hi ⊢; simp only [hd, ↓reduceIte] at hi; exact hi)) hl x
          (fun i => by
        have hi := hx i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitLeft, tBox]; simp only [↓reduceIte]; exact ⟨hi.1, hle⟩
        · dsimp only [boxSplitLeft, tBox]; simp only [hd, ↓reduceIte]; exact hi)
    · exact ihr (boxSplitRight cur dim cut) (fun y hy => hsub y (fun i => by
        have hi := hy i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitRight, tBox] at hi ⊢; simp only [↓reduceIte] at hi
          exact ⟨le_trans hlo_cR hi.1, hi.2⟩
        · dsimp only [boxSplitRight, tBox] at hi ⊢; simp only [hd, ↓reduceIte] at hi; exact hi)) hr
          x (fun i => by
        have hi := hx i; by_cases hd : i = dim
        · subst hd; dsimp only [boxSplitRight, tBox]; simp only [↓reduceIte]; exact ⟨le_of_not_ge
          hle, hi.2⟩
        · dsimp only [boxSplitRight, tBox]; simp only [hd, ↓reduceIte]; exact hi)
  | monoPin dim toHi tags sqrts child ih =>
    intro cur hsub hchk x hx
    unfold checkTree2B at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases ho : ev tags sqrts (mkSBox56 cur) with
      | none => rw [ho] at hchk; cases hchk
      | some out =>
        rw [ho] at hchk
        cases hm : sCheckMonoDir56 (mkSBox56 cur) (ajToSJet (mkSBox56 cur) out) dim toHi with
        | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hchk
        | true =>
          simp only [hm, ↓reduceIte] at hchk
          have hle := sCheckMonoDir56_sound hv (hev tags sqrts cur out hsub hv ho).toSActiveEncl dim
            toHi hm x hx
          set v := if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ)
          have hcur_le : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
            exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp
              (List.all_eq_true.mp hv dim (List.mem_finRange dim))
          have hpin_mem : (tBox (boxPinFace cur dim toHi)).mem (Function.update x dim v) := fun i =>
            by
            by_cases hi : i = dim
            · subst hi; cases toHi <;> simp [boxPinFace, tBox, v]
            · simpa [boxPinFace, tBox, hi] using hx i
          have hpin_sub : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y := fun y
            hy =>
            hsub y fun i => by
              have hi := hy i
              dsimp only [boxPinFace, tBox] at hi
              dsimp only [tBox]
              by_cases hd : i = dim
              · subst hd
                cases toHi
                · simp only [Bool.false_eq_true, ↓reduceIte] at hi
                  exact ⟨hi.1, hi.2.trans hcur_le⟩
                · simp only [↓reduceIte] at hi
                  exact ⟨hcur_le.trans hi.1, hi.2⟩
              · simpa only [hd, ↓reduceIte] using hi
          exact lt_of_lt_of_le (ih (boxPinFace cur dim toHi) hpin_sub hchk _ hpin_mem) hle
  | _ => intro _ _ hchk; unfold checkTree2B at hchk; cases hchk

private theorem upsXSquares_partial1 (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let f : (Fin 6 → ℝ) → ℝ := fun x => upsX (x p * x p) (x q * x q) (x r * x r)
    ∀ i x, partial1 i f x =
        (if i = p then 4 * (x p * (x q * x q + x r * x r - x p * x p)) else 0) +
        (if i = q then 4 * (x q * (x p * x p + x r * x r - x q * x q)) else 0) +
        (if i = r then 4 * (x r * (x p * x p + x q * x q - x r * x r)) else 0) := by
  intro f i x
  have hsq : ∀ k : Fin 6, ∀ x, HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k) _ x :=
    fun k x => (hasFDerivAtCoord6 k x).mul (hasFDerivAtCoord6 k x)
  have hf_eq : f = fun y : Fin 6 → ℝ => 4 * ((y p * y p) * (y q * y q)) - (y p * y p + y q * y q -
    y r * y r) * (y p * y p + y q * y q - y r * y r) := by
    funext y; dsimp only [f]; unfold upsX; ring
  have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y p * y p * (y q * y q)) - (y p * y p + y q * y
    q - y r * y r) * (y p * y p + y q * y q - y r * y r)) _ x :=
    (((hsq p x).mul (hsq q x)).const_mul 4).sub
      (((hsq p x).add (hsq q x) |>.sub (hsq r x)).mul ((hsq p x).add (hsq q x) |>.sub (hsq r x)))
  unfold partial1; rw [hf_eq, hd.fderiv]
  have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
  have c_sub : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f - g) v = f v - g v := fun _ _ _ => rfl
  have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
  have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
    _ _ => rfl
  by_cases h1 : i = p
  · simp only [h1, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, hpq, hpr, hpq.symm, hpr.symm, mul_one, mul_zero, add_zero, zero_add,
    sub_zero]; ring
  · by_cases h2 : i = q
    · simp only [h2, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply,
      Pi.single_apply, hpq, hpq.symm, hqr, hqr.symm, mul_one, mul_zero, add_zero, zero_add,
      sub_zero]; ring
    · by_cases h3 : i = r
      · simp only [h3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
        Pi.sub_apply, Pi.single_apply, hpr, hqr, hpr.symm, hqr.symm, mul_one, mul_zero, add_zero,
        zero_add, zero_sub]; ring
      · simp only [h1, h2, h3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
        Pi.sub_apply, Pi.single_apply, Ne.symm h1, Ne.symm h2, Ne.symm h3, mul_zero, add_zero,
        sub_zero]

private theorem upsXSquares_partial2 (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let f : (Fin 6 → ℝ) → ℝ := fun x => upsX (x p * x p) (x q * x q) (x r * x r)
    ∀ j i x, partial2 j i f x =
        if i = p ∧ j = p then 4 * (x q * x q + x r * x r - 3 * (x p * x p))
        else if i = q ∧ j = q then 4 * (x p * x p + x r * x r - 3 * (x q * x q))
        else if i = r ∧ j = r then 4 * (x p * x p + x q * x q - 3 * (x r * x r))
        else if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 8 * (x p * x q)
        else if (i = p ∧ j = r) ∨ (i = r ∧ j = p) then 8 * (x p * x r)
        else if (i = q ∧ j = r) ∨ (i = r ∧ j = q) then 8 * (x q * x r)
        else 0 := by
  intro f j i x
  have hsq : ∀ k : Fin 6, ∀ x, HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k) _ x :=
    fun k x => (hasFDerivAtCoord6 k x).mul (hasFDerivAtCoord6 k x)
  have hp1 := upsXSquares_partial1 p q r hpq hpr hqr
  dsimp only at hp1
  unfold partial2; rw [show (fun y => partial1 i f y) = _ from funext (hp1 i)]
  have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
  have c_sub : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f - g) v = f v - g v := fun _ _ _ => rfl
  have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
  have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
    _ _ => rfl
  by_cases h1 : i = p
  · simp only [h1, ↓reduceIte, hpq, hpr, add_zero]
    have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y p * (y q * y q + y r * y r - y p * y p))) _
      x :=
      ((hasFDerivAtCoord6 p x).mul (((hsq q x).add (hsq r x)).sub (hsq p x))).const_mul 4
    rw [hd.fderiv]
    by_cases hj1 : j = p
    · simp only [hj1, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply, Pi.sub_apply,
      Pi.single_apply, hpq.symm, hpr.symm, and_self,
      mul_one, mul_zero, add_zero, zero_sub]; ring
    · by_cases hj2 : j = q
      · simp only [hj2, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
        Pi.sub_apply, Pi.single_apply, hpq, hpq.symm, hqr, hqr.symm, and_self, and_false,
        false_and, true_or, mul_one, mul_zero, add_zero, sub_zero];
        ring
      · by_cases hj3 : j = r
        · simp only [hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
          Pi.sub_apply, Pi.single_apply, hpr, hqr, hpr.symm, hqr.symm, and_self, and_false,
          false_and, true_or, or_self, mul_one, mul_zero, add_zero, zero_add, sub_zero]; ring
        · simp only [hj1, hj2, hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
          Pi.sub_apply, Pi.single_apply, Ne.symm hj1, Ne.symm hj2, Ne.symm hj3, and_false,
          or_self, mul_zero, add_zero, sub_zero]
  · by_cases h2 : i = q
    · simp only [h2, hpq.symm, ↓reduceIte, hqr, zero_add, add_zero]
      have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y q * (y p * y p + y r * y r - y q * y q)))
        _ x :=
        ((hasFDerivAtCoord6 q x).mul (((hsq p x).add (hsq r x)).sub (hsq q x))).const_mul 4
      rw [hd.fderiv]
      by_cases hj1 : j = p
      · simp only [hj1, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
        Pi.sub_apply, Pi.single_apply, hpq, hpr, hpq.symm, hpr.symm, and_self,
        and_false, false_and, or_true, mul_one, mul_zero, add_zero, sub_zero]; ring
      · by_cases hj2 : j = q
        · simp only [hj2, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
          Pi.sub_apply, Pi.single_apply, hpq, hpq.symm, hqr.symm, and_self,
          mul_one, mul_zero, add_zero, zero_sub]; ring
        · by_cases hj3 : j = r
          · simp only [hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
            Pi.sub_apply, Pi.single_apply, hpr, hqr, hpr.symm, hqr.symm, and_self,
            and_false, false_and, true_or, or_self, mul_one, mul_zero, add_zero,
            zero_add, sub_zero]; ring
          · simp only [hj1, hj2, hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj,
            Pi.add_apply, Pi.sub_apply, Pi.single_apply, Ne.symm hj1, Ne.symm hj2, Ne.symm hj3,
            and_false, or_self, mul_zero, add_zero, sub_zero]
    · by_cases h3 : i = r
      · simp only [h3, hpr.symm, hqr.symm, ↓reduceIte, zero_add]
        have hd : HasFDerivAt (fun y : Fin 6 → ℝ => 4 * (y r * (y p * y p + y q * y q - y r * y
          r))) _ x :=
          ((hasFDerivAtCoord6 r x).mul (((hsq p x).add (hsq q x)).sub (hsq r x))).const_mul 4
        rw [hd.fderiv]
        by_cases hj1 : j = p
        · simp only [hj1, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
          Pi.sub_apply, Pi.single_apply, hpq, hpr, hpq.symm, hpr.symm, and_self,
          and_false, false_and, or_true, or_self, mul_one, mul_zero, add_zero,
          sub_zero]; ring
        · by_cases hj2 : j = q
          · simp only [hj2, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
            Pi.sub_apply, Pi.single_apply, hpq, hpq.symm, hqr, hqr.symm, and_self,
            and_false, false_and, or_true, or_self, mul_one, mul_zero, add_zero,
            zero_add, sub_zero]; ring
          · by_cases hj3 : j = r
            · simp only [hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj, Pi.add_apply,
              Pi.sub_apply, Pi.single_apply, hpr, hqr, hpr.symm, hqr.symm,
              and_self, mul_one, mul_zero, add_zero,
              zero_sub]; ring
            · simp only [hj1, hj2, hj3, ↓reduceIte, coord, c_sub, c_add, c_smul, c_proj,
              Pi.add_apply, Pi.sub_apply, Pi.single_apply, Ne.symm hj1, Ne.symm hj2, Ne.symm hj3,
              and_false, or_self, mul_zero, add_zero, sub_zero]
      · simp only [h1, h2, h3, ↓reduceIte, false_and, or_self, add_zero, fderiv_const_apply]; rfl

private theorem mkUps3AJ_encl (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    let box := mkSBox56 b
    let yp := box.c.get p; let yq := box.c.get q; let yr := box.c.get r
    let Yp := ziInfL yp (box.w.get p)
    let Yq := ziInfL yq (box.w.get q)
    let Yr := ziInfL yr (box.w.get r)
    let xp := siMul56K yp yp; let xq := siMul56K yq yq; let xr := siMul56K yr yr
    let Xp := siMul56K Yp Yp; let Xq := siMul56K Yq Yq; let Xr := siMul56K Yr Yr
    let a := siSubK (siAddK xq xr) xp
    let b' := siSubK (siAddK xp xr) xq
    let c := siSubK (siAddK xp xq) xr
    let hpp := siDblK (siDblK (siSubK (siAddK Xq Xr) (siAddK (siDblK Xp) Xp)))
    let hqq := siDblK (siDblK (siSubK (siAddK Xp Xr) (siAddK (siDblK Xq) Xq)))
    let hrr := siDblK (siDblK (siSubK (siAddK Xp Xq) (siAddK (siDblK Xr) Xr)))
    let hpqH := siDblK (siDblK (siDblK (siMul56K Yp Yq)))
    let hprH := siDblK (siDblK (siDblK (siMul56K Yp Yr)))
    let hqrH := siDblK (siDblK (siDblK (siMul56K Yq Yr)))
    let f : (Fin 6 → ℝ) → ℝ := fun x => upsX (x p * x p) (x q * x q) (x r * x r)
    let gOf (k : Fin 6) : SI :=
      if k = p then siDblK (siDblK (siMul56K yp a))
      else if k = q then siDblK (siDblK (siMul56K yq b'))
      else if k = r then siDblK (siDblK (siMul56K yr c))
      else .zero
    let hOf (i j : Fin 6) : SI :=
      if i = p ∧ j = p then hpp else if i = q ∧ j = q then hqq else if i = r ∧ j = r then hrr
      else if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then hpqH
      else if (i = p ∧ j = r) ∨ (i = r ∧ j = p) then hprH
      else if (i = q ∧ j = r) ∨ (i = r ∧ j = q) then hqrH
      else .zero
    AEncl b f ⟨siSubK (siDblK (siDblK (siMul56K xp xq))) (siMul56K (siSubK (siAddK xp xq) xr)
      (siSubK (siAddK xp xq) xr)),
      ⟨gOf 0, gOf 1, gOf 2, gOf 3, gOf 4, gOf 5⟩,
      ⟨hOf 0 0, hOf 1 0, hOf 1 1, hOf 2 0, hOf 2 1, hOf 2 2, hOf 3 0, hOf 3 1, hOf 3 2, hOf 3 3,
       hOf 4 0, hOf 4 1, hOf 4 2, hOf 4 3, hOf 4 4, hOf 5 0, hOf 5 1, hOf 5 2, hOf 5 3, hOf 5 4, hOf
         5 5⟩⟩ := by
  intro box yp yq yr Yp Yq Yr xp xq xr Xp Xq Xr a b' c hpp hqq hrr hpqH hprH hqrH f gOf hOf
  have hb := mkSBox56_ok hv
  have hyc : ∀ k : Fin 6, siMem (box.c.get k) (boxMidV2 b k) := hb.c_mem
  have hxc : ∀ k : Fin 6, siMem (siMul56K (box.c.get k) (box.c.get k)) (boxMidV2 b k * boxMidV2 b k)
    :=
    fun k => siMemMul56K (hyc k) (hyc k)
  have hY : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (ziInfL (box.c.get k) (box.w.get k)) (ξ k) :=
    fun k ξ hξ => siMem_ziInfL (hb.c_mem k) (sBoxOk_delta_bound hb hξ k)
  have hX : ∀ k : Fin 6, ∀ ξ, boxMemV2 b ξ →
      siMem (siMul56K (ziInfL (box.c.get k) (box.w.get k)) (ziInfL (box.c.get k) (box.w.get k))) (ξ
        k * ξ k) :=
    fun k ξ hξ => siMemMul56K (hY k ξ hξ) (hY k ξ hξ)
  have hp1 : ∀ i x, partial1 i f x =
      (if i = p then 4 * (x p * (x q * x q + x r * x r - x p * x p)) else 0) +
      (if i = q then 4 * (x q * (x p * x p + x r * x r - x q * x q)) else 0) +
      (if i = r then 4 * (x r * (x p * x p + x q * x q - x r * x r)) else 0) :=
    upsXSquares_partial1 p q r hpq hpr hqr
  have hp2 : ∀ j i x, partial2 j i f x =
      if i = p ∧ j = p then 4 * (x q * x q + x r * x r - 3 * (x p * x p))
      else if i = q ∧ j = q then 4 * (x p * x p + x r * x r - 3 * (x q * x q))
      else if i = r ∧ j = r then 4 * (x p * x p + x q * x q - 3 * (x r * x r))
      else if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 8 * (x p * x q)
      else if (i = p ∧ j = r) ∨ (i = r ∧ j = p) then 8 * (x p * x r)
      else if (i = q ∧ j = r) ∨ (i = r ∧ j = q) then 8 * (x q * x r)
      else 0 :=
    upsXSquares_partial2 p q r hpq hpr hqr
  refine ⟨hv, fun x _ => by dsimp only [f]; unfold upsX; fun_prop, ?_, ?_, ?_⟩
  · have hm := siMemSubK (siMemDblK (siMemDblK (siMemMul56K (hxc p) (hxc q))))
      (siMemMul56K (siMemSubK (siMemAddK (hxc p) (hxc q)) (hxc r)) (siMemSubK (siMemAddK (hxc
        p) (hxc q)) (hxc r)))
    exact siMem_eq_r hm (by dsimp only [f]; unfold upsX; ring)
  · intro i
    rw [hp1 i]
    have hg_step : siMem (gOf i)
        ((if i = p then 4 * (boxMidV2 b p * (boxMidV2 b q * boxMidV2 b q + boxMidV2 b r * boxMidV2 b
          r - boxMidV2 b p * boxMidV2 b p)) else 0) +
         (if i = q then 4 * (boxMidV2 b q * (boxMidV2 b p * boxMidV2 b p + boxMidV2 b r * boxMidV2 b
           r - boxMidV2 b q * boxMidV2 b q)) else 0) +
         (if i = r then 4 * (boxMidV2 b r * (boxMidV2 b p * boxMidV2 b p + boxMidV2 b q * boxMidV2 b
           q - boxMidV2 b r * boxMidV2 b r)) else 0)) := by
      dsimp only [gOf]
      by_cases h1 : i = p
      · simp only [h1, ↓reduceIte, hpq, hpr, add_zero]
        exact siMem_eq_r (siMemDblK (siMemDblK (siMemMul56K (hyc p) (siMemSubK (siMemAddK (hxc
          q) (hxc r)) (hxc p))))) (by ring)
      · by_cases h2 : i = q
        · simp only [h2, hpq.symm, ↓reduceIte, hqr, zero_add, add_zero]
          exact siMem_eq_r (siMemDblK (siMemDblK (siMemMul56K (hyc q) (siMemSubK (siMemAddK
            (hxc p) (hxc r)) (hxc q))))) (by ring)
        · by_cases h3 : i = r
          · simp only [h3, hpr.symm, hqr.symm, ↓reduceIte, zero_add]
            exact siMem_eq_r (siMemDblK (siMemDblK (siMemMul56K (hyc r) (siMemSubK (siMemAddK
              (hxc p) (hxc q)) (hxc r))))) (by ring)
          · simp only [h1, h2, h3, ↓reduceIte, add_zero]; exact siMem_zero
    fin_cases i <;> simpa [afgGet] using hg_step
  · intro i j ξ hξ
    rw [hp2 j i ξ]
    have hh_step : siMem (hOf j i)
        (if i = p ∧ j = p then 4 * (ξ q * ξ q + ξ r * ξ r - 3 * (ξ p * ξ p))
         else if i = q ∧ j = q then 4 * (ξ p * ξ p + ξ r * ξ r - 3 * (ξ q * ξ q))
         else if i = r ∧ j = r then 4 * (ξ p * ξ p + ξ q * ξ q - 3 * (ξ r * ξ r))
         else if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 8 * (ξ p * ξ q)
         else if (i = p ∧ j = r) ∨ (i = r ∧ j = p) then 8 * (ξ p * ξ r)
         else if (i = q ∧ j = r) ∨ (i = r ∧ j = q) then 8 * (ξ q * ξ r)
         else 0) := by
      have hsym : ∀ a b : Fin 6, hOf a b = hOf b a := fun a b => by
        dsimp only [hOf]; by_cases ha : a = b
        · subst ha; rfl
        · simp [and_comm, or_comm]
      rw [hsym j i]; dsimp only [hOf]
      split_ifs
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemSubK (siMemAddK (hX q ξ hξ) (hX r ξ hξ))
        (siMemAddK (siMemDblK (hX p ξ hξ)) (hX p ξ hξ))))) (by ring)
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemSubK (siMemAddK (hX p ξ hξ) (hX r ξ hξ))
        (siMemAddK (siMemDblK (hX q ξ hξ)) (hX q ξ hξ))))) (by ring)
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemSubK (siMemAddK (hX p ξ hξ) (hX q ξ hξ))
        (siMemAddK (siMemDblK (hX r ξ hξ)) (hX r ξ hξ))))) (by ring)
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemDblK (siMemMul56K (hY p ξ hξ) (hY q ξ
        hξ))))) (by ring)
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemDblK (siMemMul56K (hY p ξ hξ) (hY r ξ
        hξ))))) (by ring)
      · exact siMem_eq_r (siMemDblK (siMemDblK (siMemDblK (siMemMul56K (hY q ξ hξ) (hY r ξ
        hξ))))) (by ring)
      · exact siMem_zero
    have hsym : ∀ a b : Fin 6, hOf a b = hOf b a := fun a b => by
      dsimp only [hOf]; by_cases ha : a = b
      · subst ha; rfl
      · simp [and_comm, or_comm]
    fin_cases i <;> fin_cases j <;> simp only [afhGet] <;>
      first | exact hh_step | (rw [hsym]; exact hh_step)

private theorem mkQuadDiagAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (k : Fin 6 → SI) (kR : Fin 6 → ℝ) (hk : ∀ i : Fin 6, siMem (k i) (kR i)) :
    let box := mkSBox56 b
    AEncl b (fun x => ∑ i : Fin 6, kR i * (x i * x i))
      (mkQuadDiagAJ
        (siMul56K box.c.c0 box.c.c0) (siMul56K box.c.c1 box.c.c1) (siMul56K box.c.c2 box.c.c2)
        (siMul56K box.c.c3 box.c.c3) (siMul56K box.c.c4 box.c.c4) (siMul56K box.c.c5 box.c.c5)
        box.c.c0 box.c.c1 box.c.c2 box.c.c3 box.c.c4 box.c.c5
        (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) := by
  intro box
  have hb := mkSBox56_ok hv
  have hyc : ∀ i : Fin 6, siMem (box.c.get i) (boxMidV2 b i) := hb.c_mem
  have hxc : ∀ i : Fin 6, siMem (siMul56K (box.c.get i) (box.c.get i)) (boxMidV2 b i * boxMidV2 b i)
    :=
    fun i => siMemMul56K (hyc i) (hyc i)
  have hsq : ∀ i : Fin 6, ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => kR i * (y i * y i)) x :=
    fun i _ => contDiffAt_const.mul ((contDiffCoord6Lp i).contDiffAt.mul (contDiffCoord6Lp
      i).contDiffAt)
  have hp1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => ∑ m : Fin 6, kR m * (y m * y m)) x = (2 * kR i)
    * x i := by
    intro i x
    have hf : HasFDerivAt (fun y : Fin 6 → ℝ => ∑ m : Fin 6, kR m * (y m * y m)) _ x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun m _ =>
        ((hasFDerivAtCoord6 m x).mul (hasFDerivAtCoord6 m x)).const_mul (kR m)
    unfold partial1; rw [hf.fderiv]
    have c_add : ∀ (f g : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (f + g) v = f v + g v := fun _ _ _ => rfl
    have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
    have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
      _ _ => rfl
    simp only [Fin.sum_univ_six, c_add, c_smul, c_proj, coord, Pi.single_apply]
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]; ring
  have hp2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => ∑ m : Fin 6, kR m * (y m * y m)) x =
      if j = i then 2 * kR i else 0 := by
    intro j i x
    unfold partial2; rw [show (fun y => partial1 i _ y) = fun y => (2 * kR i) * y i from funext (hp1
      i)]
    have hf : HasFDerivAt (fun y : Fin 6 → ℝ => (2 * kR i) * y i) _ x :=
      (hasFDerivAtCoord6 i x).const_mul (2 * kR i)
    rw [hf.fderiv]
    have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
    have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m := fun
      _ _ => rfl
    by_cases h : j = i <;> simp only [h, ↓reduceIte, coord, c_smul, c_proj, Pi.single_apply,
      mul_one, mul_zero, eq_comm]
  refine ⟨hv, fun x _ => ContDiffAt.sum fun i _ => hsq i x, ?_, ?_, ?_⟩
  · have hm := siMemAddK
      (siMemAddK (siMemAddK (siMemMul56K (hk 0) (hxc 0)) (siMemMul56K (hk 1) (hxc 1)))
        (siMemMul56K (hk 2) (hxc 2)))
      (siMemAddK (siMemAddK (siMemMul56K (hk 3) (hxc 3)) (siMemMul56K (hk 4) (hxc 4)))
        (siMemMul56K (hk 5) (hxc 5)))
    exact siMem_eq_r hm (by simp only [Fin.sum_univ_six]; ring)
  · intro i
    rw [hp1 i]
    fin_cases i
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 0)) (hyc 0)) (by
        change _ = 2 * kR 0 * boxMidV2 b 0
        ring)
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 1)) (hyc 1)) (by
        change _ = 2 * kR 1 * boxMidV2 b 1
        ring)
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 2)) (hyc 2)) (by
        change _ = 2 * kR 2 * boxMidV2 b 2
        ring)
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 3)) (hyc 3)) (by
        change _ = 2 * kR 3 * boxMidV2 b 3
        ring)
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 4)) (hyc 4)) (by
        change _ = 2 * kR 4 * boxMidV2 b 4
        ring)
    · exact siMem_eq_r (siMemMul56K (siMemDblK (hk 5)) (hyc 5)) (by
        change _ = 2 * kR 5 * boxMidV2 b 5
        ring)
  · intro i j ξ _
    rw [hp2 j i ξ]
    fin_cases i <;> fin_cases j <;> simp only [afhGet, mkQuadDiagAJ, Fin.isValue,
      ↓reduceIte] <;>
      first
      | exact siMem_eq_r (siMemDblK (hk 0)) (by change _ = 2 * kR 0; ring)
      | exact siMem_eq_r (siMemDblK (hk 1)) (by change _ = 2 * kR 1; ring)
      | exact siMem_eq_r (siMemDblK (hk 2)) (by change _ = 2 * kR 2; ring)
      | exact siMem_eq_r (siMemDblK (hk 3)) (by change _ = 2 * kR 3; ring)
      | exact siMem_eq_r (siMemDblK (hk 4)) (by change _ = 2 * kR 4; ring)
      | exact siMem_eq_r (siMemDblK (hk 5)) (by change _ = 2 * kR 5; ring)
      | exact siMem_zero

private theorem mkInvCoordAJ_encl (k : Fin 3) (hk : k.val = 1 ∨ k.val = 2) {b : CBox6}
    (hv : boxValidB b.lo b.hi = true) {R : AJ}
    (hok : mkInvCoordAJ k.val ((mkSBox56 b).c.get ⟨k.val, by omega⟩)
      (ziInfL ((mkSBox56 b).c.get ⟨k.val, by omega⟩) ((mkSBox56 b).w.get ⟨k.val, by omega⟩)) = some
        R) :
    AEncl b (fun x => (x ⟨k.val, by omega⟩)⁻¹) R := by
  set box := mkSBox56 b
  set kf : Fin 6 := ⟨k.val, by omega⟩
  have hb := mkSBox56_ok hv
  unfold mkInvCoordAJ at hok
  obtain ⟨iv, hiv_ok, hok⟩ := optSomeLp hok
  obtain ⟨iB, hiB_ok, hok⟩ := optSomeLp hok
  injection hok with hR; subst hR
  rw [siInvPos56K_eq] at hiv_ok hiB_ok
  have hY : ∀ ξ, boxMemV2 b ξ → siMem (ziInfL (box.c.get kf) (box.w.get kf)) (ξ kf) :=
    fun ξ hξ => siMem_ziInfL (hb.c_mem kf) (sBoxOk_delta_bound hb hξ kf)
  have hpos : ∀ x, boxMemV2 b x → 0 < x kf := fun x hx => (siMem_invPos56 hiB_ok (hY x hx)).1
  have hv_m := (siMem_invPos56 hiv_ok (hb.c_mem kf)).2
  have hm := sBoxOk_mid_mem hb
  have hp1 : ∀ i x, boxMemV2 b x → partial1 i (fun y : Fin 6 → ℝ => (y kf)⁻¹) x =
      if i = kf then -((x kf)⁻¹ * (x kf)⁻¹) else 0 := fun i x hx => by
    change partial1 i (Inv.inv ∘ fun y : Fin 6 → ℝ => y kf) x = _
    rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt (hpos x hx)))
          ((contDiffCoord6Lp kf).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i,
        partial1Coord6, (hasDerivAt_inv (ne_of_gt (hpos x hx))).deriv]
    by_cases hi : i = kf <;> simp [hi]; ring
  have hp2 : ∀ j i ξ, boxMemV2 b ξ → partial2 j i (fun y : Fin 6 → ℝ => (y kf)⁻¹) ξ =
      if i = kf ∧ j = kf then 2 * (((ξ kf)⁻¹ * (ξ kf)⁻¹) * (ξ kf)⁻¹) else 0 := fun j i ξ hξ => by
    have hev : (fun y => partial1 i (fun z : Fin 6 → ℝ => (z kf)⁻¹) y) =ᶠ[𝓝 ξ]
        fun y => if i = kf then -(((y kf) ^ 2)⁻¹) else 0 := by
      have ho : ∀ᶠ y in 𝓝 ξ, 0 < y kf :=
        (contDiffCoord6Lp kf).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds (hpos ξ hξ))
      filter_upwards [ho] with y hy
      change partial1 i (Inv.inv ∘ fun z : Fin 6 → ℝ => z kf) y = _
      rw [partial1_comp (contDiffAt_inv ℝ (ne_of_gt hy))
            ((contDiffCoord6Lp kf).contDiffAt.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i,
          partial1Coord6, (hasDerivAt_inv (ne_of_gt hy)).deriv]
      by_cases hi : i = kf <;> simp [hi, pow_two]
    unfold partial2; rw [hev.fderiv_eq]
    by_cases hi : i = kf
    · subst hi; simp only [↓reduceIte, true_and]
      have hne : ξ kf ≠ 0 := ne_of_gt (hpos ξ hξ)
      have hd0 : HasFDerivAt (fun y : Fin 6 → ℝ => ((y kf) ^ 2)⁻¹) _ ξ :=
        (hasDerivAt_inv (pow_ne_zero 2 hne)).comp_hasFDerivAt ξ ((hasFDerivAtCoord6 kf ξ).pow 2)
      rw [show (fun y : Fin 6 → ℝ => -((y kf) ^ 2)⁻¹) = -(fun y : Fin 6 → ℝ => ((y kf) ^ 2)⁻¹) from
        rfl, hd0.neg.fderiv]
      have c_neg : ∀ (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (-f) v = -f v := fun _ _ => rfl
      have c_smul : ∀ (c : ℝ) (f : (Fin 6 → ℝ) →L[ℝ] ℝ) (v), (c • f) v = c * f v := fun _ _ _ => rfl
      have c_proj : ∀ (m : Fin 6) (v : Fin 6 → ℝ), ContinuousLinearMap.proj (R := ℝ) m v = v m :=
        fun _ _ => rfl
      by_cases hj : j = kf
      · simp only [hj, ↓reduceIte, coord, c_neg, c_smul, c_proj, Pi.single_apply, mul_one, pow_two,
        nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]; field_simp [hne]
      · simp only [hj, Ne.symm hj, ↓reduceIte, coord, c_neg, c_smul, c_proj, Pi.single_apply,
        mul_zero, neg_zero]
    · simp only [hi, ↓reduceIte, fderiv_const_apply]; rfl
  rcases hk with h1 | h2
  · have hkf : kf = 1 := Fin.ext h1
    simp only [h1]
    refine ⟨hv, ?_, hv_m, ?_, ?_⟩
    · intro x hx
      exact (contDiffAt_inv ℝ (ne_of_gt (hpos x hx))).comp x (contDiffCoord6Lp kf).contDiffAt
    · intro i
      have hc : siMem iv (boxMidV2 b 1)⁻¹ := hkf ▸ hv_m
      rw [hp1 i _ hm, hkf]
      fin_cases i <;> first | exact siMem_zero | exact siMemNegK (siMemMul56K hc hc)
    · intro i j ξ hξ
      have hb_m := (siMem_invPos56 hiB_ok (hY ξ hξ)).2
      rw [hp2 j i ξ hξ, hkf]
      have hb_cube := siMemDblK (siMemMul56K (siMemMul56K hb_m hb_m) hb_m)
      fin_cases i <;> fin_cases j <;>
        first | exact siMem_zero | exact siMem_eq_r hb_cube (by simp [hkf]; ring)
  · have hkf : kf = 2 := Fin.ext h2
    simp only [h2]
    refine ⟨hv, ?_, hv_m, ?_, ?_⟩
    · intro x hx
      exact (contDiffAt_inv ℝ (ne_of_gt (hpos x hx))).comp x (contDiffCoord6Lp kf).contDiffAt
    · intro i
      have hc : siMem iv (boxMidV2 b 2)⁻¹ := hkf ▸ hv_m
      rw [hp1 i _ hm, hkf]
      fin_cases i <;> first | exact siMem_zero | exact siMemNegK (siMemMul56K hc hc)
    · intro i j ξ hξ
      have hb_m := (siMem_invPos56 hiB_ok (hY ξ hξ)).2
      rw [hp2 j i ξ hξ, hkf]
      have hb_cube := siMemDblK (siMemMul56K (siMemMul56K hb_m hb_m) hb_m)
      fin_cases i <;> fin_cases j <;>
        first | exact siMem_zero | exact siMem_eq_r hb_cube (by simp [hkf]; ring)

private theorem evalEulerTaumAAJ_encl (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2)
    (hu1 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, boxMemV2 b x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, boxMemV2 b x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea_pos : ∀ x, boxMemV2 b x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hok : evalEulerTaumAAJ aDih c0 cy sig sq (mkSBox56 b) = some R) :
    AEncl b (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) R := by
  unfold evalEulerTaumAAJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set box := mkSBox56 b
    have hb : SBoxOk box b := mkSBox56_ok hv
    obtain ⟨sD, hsD_ok, hok⟩ := optSomeLp hok
    obtain ⟨iEA, hiEA_ok, hok⟩ := optSomeLp hok
    obtain ⟨d0, hd0_ok, hok⟩ := optSomeLp hok
    obtain ⟨d1, hd1_ok, hok⟩ := optSomeLp hok
    obtain ⟨d2, hd2_ok, hok⟩ := optSomeLp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hv
    obtain ⟨hdel_pos, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hea := mkTwoEulerAAJ_encl hv
    obtain ⟨_, hiEA⟩ := aInvPosL_encl hea hiEA_ok
    have hsEA := aMulWithL_encl hsD hiEA (fun x hx => (aCalcVBPBL_mem hsD hx).1)
      (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i) (fun x hx => (aCalcVBPBL_mem hiEA hx).1)
      (fun i x hx => (aCalcVBPBL_mem hiEA hx).2 i)
    have hsol := aDblL_encl (aAtanL_encl hsEA)
    have hd0 := evalDihMobiusL_encl 0 (fun x hx => (hpos x hx).1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 0 hv) hd0_ok
    have hd1 := evalDihMobiusL_encl 1 (fun x hx => (hpos x hx).2.1) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 1 hv) hd1_ok
    have hd2 := evalDihMobiusL_encl 2 (fun x hx => (hpos x hx).2.2) hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i)
      (mkD4SlotAJ_encl 2 hv) hd2_ok
    set sR : ℝ := (25 / 13 : ℝ) * const1
    set aR : ℝ := (qrToQ aDih : ℝ)
    have hwt0 : AEncl b (fun x => dihYPerm 0 x * ((x 0 - 2) * sR + aR))
        (aMulByLin1 d0 (aCalcVBPBL box d0).1 (aCalcVBPBL box d0).2 0
          (siAddK (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope) (siPackQR56K aDih)) lRhoSlope
          (siAddK (siMul56K (siSubK (ziInfL box.c.c0 box.w.w0) lTwo) lRhoSlope) (siPackQR56K aDih)))
            := by
      have h := aMulByLin1_encl 0 hd0 (VA := (aCalcVBPBL box d0).1) (fun i x hx => (aCalcVBPBL_mem
        hd0 hx).2 i)
        (c0 := aR - 2 * sR) (c1 := sR)
        (siMem_eq_r (siMemAddK (siMemMul56K (siMemSubK (hb.c_mem 0) lTwo_mem) lRhoSlope_mem)
          (siMem_packQR56K aDih)) (by ring))
        lRhoSlope_mem
        (fun x hx => siMem_eq_r (siMemAddK (siMemMul56K (siMemSubK (siMem_ziInfL (hb.c_mem 0)
          (sBoxOk_delta_bound hb hx 0)) lTwo_mem) lRhoSlope_mem) (siMem_packQR56K aDih)) (by ring))
      dsimp only [Fin.val_zero] at h
      rwa [show (fun x => dihYPerm 0 x * (aR - 2 * sR + sR * x 0)) =
        fun x => dihYPerm 0 x * ((x 0 - 2) * sR + aR) from funext fun x => by ring] at h
    have hwt : ∀ (k : Fin 3) {dk : AJ}, AEncl b (fun x => dihYPerm k.val x) dk →
        AEncl b (fun x => dihYPerm k.val x * ((x ⟨k.val, by omega⟩ - 2) * sR))
          (aMulByLin1 dk (aCalcVBPBL box dk).1 (aCalcVBPBL box dk).2 k.val
            (siMul56K (siSubK (box.c.get ⟨k.val, by omega⟩) lTwo) lRhoSlope) lRhoSlope
            (siMul56K (siSubK (ziInfL (box.c.get ⟨k.val, by omega⟩) (box.w.get ⟨k.val, by omega⟩))
              lTwo) lRhoSlope)) := by
      intro k dk hdk
      set kf : Fin 6 := ⟨k.val, by omega⟩
      have h := aMulByLin1_encl kf hdk (VA := (aCalcVBPBL box dk).1) (fun i x hx => (aCalcVBPBL_mem
        hdk hx).2 i)
        (c0 := -(2 * sR)) (c1 := sR)
        (siMem_eq_r (siMemMul56K (siMemSubK (hb.c_mem kf) lTwo_mem) lRhoSlope_mem) (by ring))
        lRhoSlope_mem
        (fun x hx => siMem_eq_r (siMemMul56K (siMemSubK (siMem_ziInfL (hb.c_mem kf)
          (sBoxOk_delta_bound hb hx kf)) lTwo_mem) lRhoSlope_mem) (by ring))
      rwa [show (fun x => dihYPerm k.val x * (-(2 * sR) + sR * x kf)) =
        fun x => dihYPerm k.val x * ((x kf - 2) * sR) from funext fun x => by ring] at h
    have hacc := aAddL_encl (aAddL_encl hsol hwt0) (aAddL_encl (hwt 1 hd1) (hwt 2 hd2))
    set c0R : ℝ := (qrToQ c0 : ℝ) - sol0
    set kR : Fin 6 → ℝ := fun i => (qrToQ (cy i) : ℝ)
    have haff_m := siMem_sum6_lin c0R kR (siMemSubK (siMem_packQR56K c0) lSol0_mem) (fun i =>
      siMem_packQR56K (cy i)) hv
    set accF : (Fin 6 → ℝ) → ℝ := fun x =>
      ((Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) +
        Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹)) +
       dihYPerm 0 x * ((x 0 - 2) * sR + aR)) +
      (dihYPerm 1 x * ((x 1 - 2) * sR) + dihYPerm 2 x * ((x 2 - 2) * sR))
    have haff_cd : ∀ x, ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => c0R + ∑ i : Fin 6, y i * kR i) x := fun
      x =>
      contDiffAt_const.add (ContDiffAt.sum fun i _ => (contDiffCoord6Lp i).contDiffAt.mul
        contDiffAt_const)
    have haff_p1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) x = kR i
      := fun i x => by
      have hf : HasFDerivAt (fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR j) _ x :=
        (hasFDerivAt_const c0R x).add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hasFDerivAtCoord6 j x).mul_const (kR j)))
      unfold partial1; rw [hf.fderiv]
      fin_cases i <;> simp [Fin.sum_univ_six, coord, smul_eq_mul, mul_comm]
    have haff_p2 : ∀ j i x, partial2 j i (fun y : Fin 6 → ℝ => c0R + ∑ m : Fin 6, y m * kR m) x = 0
      := fun j i x => by
      unfold partial2; rw [show (fun y => partial1 i _ y) = fun _ => kR i from funext (haff_p1 i)];
        simp
    let solJ := aDblL (aAtanL box (aMulWithL sD iEA (aCalcVBPBL box sD).1 (aCalcVBPBL box sD).2
      (aCalcVBPBL box iEA).1 (aCalcVBPBL box iEA).2))
    let accJ := aAddL (aAddL solJ (aMulByLin1 d0 (aCalcVBPBL box d0).1 (aCalcVBPBL box d0).2 0
        (siAddK (siMul56K (siSubK box.c.c0 lTwo) lRhoSlope) (siPackQR56K aDih)) lRhoSlope
        (siAddK (siMul56K (siSubK (ziInfL box.c.c0 box.w.w0) lTwo) lRhoSlope) (siPackQR56K aDih))))
      (aAddL (aMulByLin1 d1 (aCalcVBPBL box d1).1 (aCalcVBPBL box d1).2 1 (siMul56K (siSubK box.c.c1
        lTwo) lRhoSlope) lRhoSlope (siMul56K (siSubK (ziInfL box.c.c1 box.w.w1) lTwo) lRhoSlope))
             (aMulByLin1 d2 (aCalcVBPBL box d2).1 (aCalcVBPBL box d2).2 2 (siMul56K (siSubK box.c.c2
               lTwo) lRhoSlope) lRhoSlope (siMul56K (siSubK (ziInfL box.c.c2 box.w.w2) lTwo)
               lRhoSlope)))
    let k0 := siPackQR56K (cy 0); let k1 := siPackQR56K (cy 1); let k2 := siPackQR56K (cy 2)
    let k3 := siPackQR56K (cy 3); let k4 := siPackQR56K (cy 4); let k5 := siPackQR56K (cy 5)
    let affV := siAddK (siSubK (siPackQR56K c0) lSol0)
      (siAddK (siAddK (siAddK (siMul56K box.c.c0 k0) (siMul56K box.c.c1 k1)) (siMul56K box.c.c2 k2))
              (siAddK (siAddK (siMul56K box.c.c3 k3) (siMul56K box.c.c4 k4)) (siMul56K box.c.c5
                k5)))
    have htot : AEncl b (fun x => accF x + (c0R + ∑ i : Fin 6, x i * kR i))
        ⟨siAddK accJ.v affV,
         ⟨siAddK accJ.g.g0 k0, siAddK accJ.g.g1 k1, siAddK accJ.g.g2 k2,
          siAddK accJ.g.g3 k3, siAddK accJ.g.g4 k4, siAddK accJ.g.g5 k5⟩,
         accJ.h⟩ := by
      refine ⟨hv, fun x hx => (hacc.diff2 x hx).add (haff_cd x), siMemAddK hacc.v_mem haff_m.1, ?_,
        ?_⟩
      · intro i
        have hp := partial1_add (f := accF) (g := fun y : Fin 6 → ℝ => c0R + ∑ j : Fin 6, y j * kR
          j)
          ((hacc.diff2 _ hacc.mid_mem).of_le (by norm_num)) ((haff_cd _).of_le (by norm_num)) i
        rw [hp, haff_p1]
        have hg := hacc.g_mem i; have hk := siMem_packQR56K (cy i)
        fin_cases i <;> exact siMemAddK hg hk
      · intro i j ξ hξ
        have hp := partial2_add (f := accF) (g := fun y : Fin 6 → ℝ => c0R + ∑ m : Fin 6, y m * kR
          m)
          (hacc.diff2 ξ hξ) (haff_cd ξ) j i
        rw [hp, haff_p2, add_zero]
        exact hacc.e_mem i j ξ hξ
    refine aEncl_of_ev htot fun x hx => ?_
    have ho : ∀ᶠ y in 𝓝 x, (0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2) ∧
        0 < upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5) ∧
        0 < upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) ∧
        0 < upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4) ∧
        0 < twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) ∧
        0 < deltaXY y := by
      have hc0 := (contDiffCoord6Lp 0).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).1)
      have hc1 := (contDiffCoord6Lp 1).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.1)
      have hc2 := (contDiffCoord6Lp 2).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds
        (hpos x hx).2.2)
      have hcd_u1 : Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5)) := by
        unfold upsX; fun_prop
      have hcd_u2 : Continuous (fun y : Fin 6 → ℝ => upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)) := by
        unfold upsX; fun_prop
      have hcd_u3 : Continuous (fun y : Fin 6 → ℝ => upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4)) := by
        unfold upsX; fun_prop
      have hcd_ea : Continuous (fun y : Fin 6 → ℝ => twoEulerAY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))
        := by unfold twoEulerAY; fun_prop
      have hcd_d : Continuous deltaXY := by unfold deltaXY deltaX; fun_prop
      filter_upwards [hc0, hc1, hc2,
        hcd_u1.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu1 x hx)),
        hcd_u2.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu2 x hx)),
        hcd_u3.continuousAt.eventually (isOpen_Ioi.mem_nhds (hu3 x hx)),
        hcd_ea.continuousAt.eventually (isOpen_Ioi.mem_nhds (hea_pos x hx)),
        hcd_d.continuousAt.eventually (isOpen_Ioi.mem_nhds (hdel_pos x hx))]
        with y y0 y1 y2 U1 U2 U3 EA D
      exact ⟨⟨y0, y1, y2⟩, U1, U2, U3, EA, D⟩
    filter_upwards [ho] with y ⟨⟨y0, y1, y2⟩, U1, U2, U3, EA, D⟩
    have ht := taumCombo_eq_eulerTaum aR (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) y0 y1 y2 U1 U2 U3 EA D
    unfold eulerTaumTarget accF
    change _ = taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + aR * dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y
      5) + (qrToQ c0 : ℝ) + ∑ i : Fin 6, y i * kR i
    rw [ht]
    have hy0 : dihYPerm 0 y = dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) := rfl
    have hy1 : dihYPerm 1 y = dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) := rfl
    have hy2 : dihYPerm 2 y = dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) := rfl
    rw [hy0, hy1, hy2]
    dsimp [c0R, sR, aR]
    unfold deltaXY deltaY
    ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

private theorem evalDirtyDeriv0AJ_encl (aDih : QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hpos : ∀ x, boxMemV2 b x → 0 < x 0)
    (hok : evalDirtyDeriv0AJ aDih sig sq (mkSBox56 b) = some R) :
    AEncl b (dirtyDerivTarget 0 false (qrToQ aDih : ℝ)) R := by
  unfold evalDirtyDeriv0AJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set box := mkSBox56 b
    have hb : SBoxOk box b := mkSBox56_ok hv
    obtain ⟨sD, hsD_ok, hok⟩ := optSomeLp hok
    obtain ⟨dih0, hdih0_ok, hok⟩ := optSomeLp hok
    obtain ⟨invU126, hiU1_ok, hok⟩ := optSomeLp hok
    obtain ⟨invU135, hiU2_ok, hok⟩ := optSomeLp hok
    obtain ⟨invSD, hiSD_ok, hok⟩ := optSomeLp hok
    obtain ⟨iy1, hiy1_ok, hok⟩ := optSomeLp hok
    obtain ⟨iy2, hiy2_ok, hok⟩ := optSomeLp hok
    injection hok with hR; subst hR
    have hD := mkDeltaAJ_encl hv
    obtain ⟨hdel_pos, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hd41 := mkD4SlotAJ_encl 0 hv
    have hd42 := mkD4SlotAJ_encl 1 hv
    have hd43 := mkD4SlotAJ_encl 2 hv
    have hdih0 := evalDihMobiusL_encl 0 hpos hdel_pos hsD
      (fun x hx => (aCalcVBPBL_mem hsD hx).1) (fun i x hx => (aCalcVBPBL_mem hsD hx).2 i) hd41
        hdih0_ok
    have hu126 := mkUps3AJ_encl 0 1 5 (by decide) (by decide) (by decide) hv
    have hu135 := mkUps3AJ_encl 0 2 4 (by decide) (by decide) (by decide) hv
    obtain ⟨_, hiU1⟩ := aInvPosL_encl hu126 hiU1_ok
    obtain ⟨_, hiU2⟩ := aInvPosL_encl hu135 hiU2_ok
    obtain ⟨_, hiSD⟩ := aInvPosL_encl hsD hiSD_ok
    have hiy1 := mkInvCoordAJ_encl 1 (Or.inl rfl) hv hiy1_ok
    have hiy2 := mkInvCoordAJ_encl 2 (Or.inr rfl) hv hiy2_ok
    have hmul : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl b f A → AEncl b g B →
        AEncl b (fun x => f x * g x) (aMulWithL A B (aCalcVBPBL box A).1 (aCalcVBPBL box A).2
          (aCalcVBPBL box B).1 (aCalcVBPBL box B).2) :=
      fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
        (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
        (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)
    have hq_e : ∀ (k : Fin 6 → SI) (kR : Fin 6 → ℝ), (∀ i, siMem (k i) (kR i)) →
        AEncl b (fun x => ∑ i : Fin 6, kR i * (x i * x i)) _ :=
      fun k kR hk => mkQuadDiagAJ_encl hv k kR hk
    have hn1 : siMem (siNegK lOne) (-1 : ℝ) := siMemNegK lOne_mem
    have hq12 := hmul (hq_e ![siNegK lOne, lOne, .zero, .zero, .zero, lOne] ![-1, 1, 0, 0, 0, 1]
      (fun i => by fin_cases i <;> first | exact hn1 | exact lOne_mem | exact siMem_zero)) hiU1
    have hq13 := hmul (hq_e ![siNegK lOne, .zero, lOne, .zero, lOne, .zero] ![-1, 0, 1, 0, 1, 0]
      (fun i => by fin_cases i <;> first | exact hn1 | exact lOne_mem | exact siMem_zero)) hiU2
    have hdd1 := hq_e ![lTwo, siNegK lOne, siNegK lOne, lTwo, siNegK lOne, siNegK lOne] ![2, -1, -1,
      2, -1, -1]
      (fun i => by fin_cases i <;> first | exact lTwo_mem | exact hn1)
    have hdd2 := hq_e ![.zero, siNegK lOne, lOne, siNegK lOne, .zero, .zero] ![0, -1, 1, -1, 0, 0]
      (fun i => by fin_cases i <;> first | exact siMem_zero | exact hn1 | exact lOne_mem)
    have hdd3 := hq_e ![.zero, lOne, siNegK lOne, siNegK lOne, .zero, .zero] ![0, 1, -1, -1, 0, 0]
      (fun i => by fin_cases i <;> first | exact siMem_zero | exact hn1 | exact lOne_mem)
    have hg1 := aAddL_encl hdd1 (hmul hd41 (aAddL_encl hq12 hq13))
    have hy0iy1 := aMulByLin1_encl 0 hiy1 (VA := (aCalcVBPBL box iy1).1) (PA := (aCalcVBPBL box
      iy1).2)
      (fun i x hx => (aCalcVBPBL_mem hiy1 hx).2 i) (c0 := 0) (c1 := 1)
      (by simpa [zero_add, one_mul] using hb.c_mem 0) lOne_mem
      (fun x hx => by simpa [zero_add, one_mul] using siMem_ziInfL (hb.c_mem 0) (sBoxOk_delta_bound
        hb hx 0))
    have hg2 := hmul hy0iy1 (aAddL_encl hdd2 (hmul hd42 hq12))
    have hy0iy2 := aMulByLin1_encl 0 hiy2 (VA := (aCalcVBPBL box iy2).1) (PA := (aCalcVBPBL box
      iy2).2)
      (fun i x hx => (aCalcVBPBL_mem hiy2 hx).2 i) (c0 := 0) (c1 := 1)
      (by simpa [zero_add, one_mul] using hb.c_mem 0) lOne_mem
      (fun x hx => by simpa [zero_add, one_mul] using siMem_ziInfL (hb.c_mem 0) (sBoxOk_delta_bound
        hb hx 0))
    have hg3 := hmul hy0iy2 (aAddL_encl hdd3 (hmul hd43 hq13))
    set sR : ℝ := (25 / 13 : ℝ) * const1
    set aR : ℝ := (qrToQ aDih : ℝ)
    have hmul_lin : ∀ (k : Fin 6) {f : (Fin 6 → ℝ) → ℝ} {A : AJ} {bv slope bVB : SI} {c0 c1 : ℝ},
        AEncl b f A → siMem bv (c0 + c1 * boxMidV2 b k) → siMem slope c1 →
        (∀ x, boxMemV2 b x → siMem bVB (c0 + c1 * x k)) →
        AEncl b (fun x => f x * (c0 + c1 * x k))
          (aMulByLin1 A (aCalcVBPBL box A).1 (aCalcVBPBL box A).2 k.val bv slope bVB) :=
      fun k {_ A _ _ _ _ _} hA hbv hsl hbVB => aMulByLin1_encl k hA (VA := (aCalcVBPBL box A).1)
        (PA := (aCalcVBPBL box A).2) (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) hbv hsl hbVB
    have he1g1 := hmul_lin (c0 := 1 + aR - 2 * sR) (c1 := sR) 0 hg1
      (siMem_eq_r (siMemAddK (siMemAddK lOne_mem (siMemMul56K (siMemSubK (hb.c_mem 0) lTwo_mem)
        lRhoSlope_mem)) (siMem_packQR56K aDih)) (by ring))
      lRhoSlope_mem
      (fun x hx => siMem_eq_r (siMemAddK (siMemAddK lOne_mem (siMemMul56K (siMemSubK
        (siMem_ziInfL (hb.c_mem 0) (sBoxOk_delta_bound hb hx 0)) lTwo_mem) lRhoSlope_mem))
        (siMem_packQR56K aDih)) (by ring))
    have he2g2 := hmul_lin (c0 := 1 - 2 * sR) (c1 := sR) 1 hg2
      (siMem_eq_r (siMemAddK lOne_mem (siMemMul56K (siMemSubK (hb.c_mem 1) lTwo_mem)
        lRhoSlope_mem)) (by ring))
      lRhoSlope_mem
      (fun x hx => siMem_eq_r (siMemAddK lOne_mem (siMemMul56K (siMemSubK (siMem_ziInfL (hb.c_mem
        1) (sBoxOk_delta_bound hb hx 1)) lTwo_mem) lRhoSlope_mem)) (by ring))
    have he3g3 := hmul_lin (c0 := 1 - 2 * sR) (c1 := sR) 2 hg3
      (siMem_eq_r (siMemAddK lOne_mem (siMemMul56K (siMemSubK (hb.c_mem 2) lTwo_mem)
        lRhoSlope_mem)) (by ring))
      lRhoSlope_mem
      (fun x hx => siMem_eq_r (siMemAddK lOne_mem (siMemMul56K (siMemSubK (siMem_ziInfL (hb.c_mem
        2) (sBoxOk_delta_bound hb hx 2)) lTwo_mem) lRhoSlope_mem)) (by ring))
    have htot := aAddL_encl (aMulKL_encl hdih0 lRhoSlope_mem) (hmul (aAddL_encl (aAddL_encl he1g1
      he2g2) he3g3) hiSD)
    refine aEncl_of_ev htot fun x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, Bool.false_eq_true, ↓reduceIte,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (0 + 3 : Nat) = 3 from rfl,
      show (1 + 3 : Nat) = 4 from rfl, show (2 + 3 : Nat) = 5 from rfl,
      dihYPerm, ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5,
      Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show ∀ h, (⟨1, h⟩ : Fin 6) = 1 from fun _ => rfl,
      show ∀ h, (⟨2, h⟩ : Fin 6) = 2 from fun _ => rfl,
      deltaXY, deltaY, Kepler.Nli.Kc.rho_eq, sR, aR]
    ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

private theorem evalCleanDerivLin2AJ_encl (cLin aDih : QR) (sig : Nat) (sq : List QR)
    {b : CBox6} {R : AJ}
    (hv : boxValidB b.lo b.hi = true) (hcne : cLin.n ≠ 0)
    (hok : evalCleanDerivLin2AJ cLin aDih sig sq (mkSBox56 b) = some R) :
    AEncl b (cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ aDih : ℝ)) R := by
  unfold evalCleanDerivLin2AJ at hok
  match sq with
  | [s0, s1, s2, s3] =>
    dsimp only at hok
    set bp := permCBox (cycEquiv 2) b
    set pb := mkSBox56 bp
    have hvp := boxValidB_permCBox (cycEquiv 2) hv
    have hpb := mkSBox56_ok hvp
    rw [(mkSBox56_permCBox_cyc 2 b).symm] at hok
    obtain ⟨sD, hsD_ok, hok⟩ := optSomeLp hok
    injection hok with hR; subst hR
    have ⟨hM0, _, hu, _, hD⟩ := mkMMp0_encl hvp
    obtain ⟨_, hsD⟩ := aSqrtL_encl hD hsD_ok
    have hmul : ∀ {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}, AEncl bp f A → AEncl bp g B →
        AEncl bp (fun x => f x * g x) (aMulWithL A B (aCalcVBPBL pb A).1 (aCalcVBPBL pb A).2
          (aCalcVBPBL pb B).1 (aCalcVBPBL pb B).2) :=
      fun hA hB => aMulWithL_encl hA hB (fun x hx => (aCalcVBPBL_mem hA hx).1)
        (fun i x hx => (aCalcVBPBL_mem hA hx).2 i) (fun x hx => (aCalcVBPBL_mem hB hx).1)
        (fun i x hx => (aCalcVBPBL_mem hB hx).2 i)
    have ha_e : ∀ (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r),
        AEncl bp (fun x => x p * x p + x q * x q - x r * x r)
          ⟨siSubK (siAddK (siMul56K (pb.c.get p) (pb.c.get p)) (siMul56K (pb.c.get q) (pb.c.get q)))
                  (siMul56K (pb.c.get r) (pb.c.get r)),
           ⟨if 0 = p then siDblK pb.c.c0 else if 0 = q then siDblK pb.c.c0 else if 0 = r then siNegK
               (siDblK pb.c.c0) else .zero,
            if 1 = p then siDblK pb.c.c1 else if 1 = q then siDblK pb.c.c1 else if 1 = r then siNegK
              (siDblK pb.c.c1) else .zero,
            if 2 = p then siDblK pb.c.c2 else if 2 = q then siDblK pb.c.c2 else if 2 = r then siNegK
              (siDblK pb.c.c2) else .zero,
            if 3 = p then siDblK pb.c.c3 else if 3 = q then siDblK pb.c.c3 else if 3 = r then siNegK
              (siDblK pb.c.c3) else .zero,
            if 4 = p then siDblK pb.c.c4 else if 4 = q then siDblK pb.c.c4 else if 4 = r then siNegK
              (siDblK pb.c.c4) else .zero,
            if 5 = p then siDblK pb.c.c5 else if 5 = q then siDblK pb.c.c5 else if 5 = r then siNegK
              (siDblK pb.c.c5) else .zero⟩,
           ⟨if 0 = p ∨ 0 = q then lTwo else if 0 = r then siNegK lTwo else .zero,
            .zero, if 1 = p ∨ 1 = q then lTwo else if 1 = r then siNegK lTwo else .zero,
            .zero, .zero, if 2 = p ∨ 2 = q then lTwo else if 2 = r then siNegK lTwo else .zero,
            .zero, .zero, .zero, if 3 = p ∨ 3 = q then lTwo else if 3 = r then siNegK lTwo else
              .zero,
            .zero, .zero, .zero, .zero, if 4 = p ∨ 4 = q then lTwo else if 4 = r then siNegK lTwo
              else .zero,
            .zero, .zero, .zero, .zero, .zero, if 5 = p ∨ 5 = q then lTwo else if 5 = r then siNegK
              lTwo else .zero⟩⟩ := by
      intro p q r hpq hpr hqr
      have hyc := hpb.c_mem
      have hxc := fun k => siMemMul56K (hyc k) (hyc k)
      have hsq_cd := fun m x => ((contDiffCoord6Lp m).contDiffAt (x := x)).mul (contDiffCoord6Lp
        m).contDiffAt
      refine ⟨hvp, fun x _ => ((hsq_cd p x).add (hsq_cd q x)).sub (hsq_cd r x), siMemSubK
        (siMemAddK (hxc p) (hxc q)) (hxc r), ?_, ?_⟩
      · intro i
        have hstep : ∀ k : Fin 6, siMem
            (if k = p then siDblK (pb.c.get k) else if k = q then siDblK (pb.c.get k) else if k = r
              then siNegK (siDblK (pb.c.get k)) else .zero)
            ((if k = p then boxMidV2 bp p + boxMidV2 bp p else 0) + (if k = q then boxMidV2 bp q +
              boxMidV2 bp q else 0) -
             (if k = r then boxMidV2 bp r + boxMidV2 bp r else 0)) := fun k => by
          by_cases h1 : k = p
          · subst h1; simp only [hpq, hpr, ↓reduceIte, add_zero, sub_zero]; exact siMemDblK (hyc _)
          · by_cases h2 : k = q
            · subst h2; simp only [h1, hqr, ↓reduceIte, zero_add, sub_zero]; exact siMemDblK (hyc
              _)
            · by_cases h3 : k = r
              · subst h3; simp only [h1, h2, ↓reduceIte, zero_add]; exact siMem_eq_r (siMemNegK
                (siMemDblK (hyc _))) (by ring)
              · simp only [h1, h2, h3, ↓reduceIte, add_zero, sub_zero]; exact siMem_zero
        rw [partial1_sub (((hsq_cd p _).add (hsq_cd q _)).of_le (by norm_num)) ((hsq_cd r _).of_le
          (by norm_num)) i,
            partial1_add ((hsq_cd p _).of_le (by norm_num)) ((hsq_cd q _).of_le (by norm_num)) i,
            partial1SqCoord6, partial1SqCoord6, partial1SqCoord6]
        have hs := hstep i; fin_cases i <;> simpa [afgGet, SBoxC.get] using hs
      · intro i j ξ _
        rw [partial2_sub ((hsq_cd p ξ).add (hsq_cd q ξ)) (hsq_cd r ξ) j i,
            partial2_add (hsq_cd p ξ) (hsq_cd q ξ) j i,
            partial2SqCoord6, partial2SqCoord6, partial2SqCoord6]
        have hdiag : ∀ k : Fin 6, siMem (if k = p ∨ k = q then lTwo else if k = r then siNegK lTwo
          else .zero)
            ((if k = p ∧ k = p then (2 : ℝ) else 0) + (if k = q ∧ k = q then 2 else 0) - (if k = r ∧
              k = r then 2 else 0)) := fun k => by
          by_cases h1 : k = p
          · subst h1; simp only [hpq, hpr, and_self, ↓reduceIte, add_zero, sub_zero]; exact lTwo_mem
          · by_cases h2 : k = q
            · subst h2; simp only [h1, hqr, and_self, ↓reduceIte, zero_add, sub_zero]; exact
              lTwo_mem
            · by_cases h3 : k = r
              · subst h3
                simp only [h1, h2, ↓reduceIte, zero_add, or_self, and_self, zero_sub]
                exact siMem_eq_r (siMemNegK lTwo_mem) (by ring)
              · simp only [h1, h2, h3, and_self, ↓reduceIte, add_zero, sub_zero]; exact siMem_zero
        by_cases hij : i = j
        · subst hij; have hd := hdiag i; fin_cases i <;> simpa [afhGet] using hd
        · simp only [show ¬(i = p ∧ j = p) from fun ⟨a, b⟩ => hij (a.trans b.symm),
                     show ¬(i = q ∧ j = q) from fun ⟨a, b⟩ => hij (a.trans b.symm),
                     show ¬(i = r ∧ j = r) from fun ⟨a, b⟩ => hij (a.trans b.symm), ↓reduceIte,
                       add_zero, sub_zero]
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact siMem_zero
    have ha1 := ha_e 1 2 3 (by decide) (by decide) (by decide)
    have ha3 := ha_e 0 1 5 (by decide) (by decide) (by decide)
    have hd42 := mkD4SlotAJ_encl 1 hvp
    have ht := aSubL_encl (hmul hd42 ha1) (hmul ha3 hu)
    have hmul_y : ∀ (k : Fin 6) {f : (Fin 6 → ℝ) → ℝ} {A : AJ}, AEncl bp f A →
        AEncl bp (fun x => f x * (0 + 1 * x k))
          (aMulByLin1 A (aCalcVBPBL pb A).1 (aCalcVBPBL pb A).2 k.val (pb.c.get k) lOne (ziInfL
            (pb.c.get k) (pb.w.get k))) :=
      fun k {_ A} hA => aMulByLin1_encl k hA (VA := (aCalcVBPBL pb A).1)
        (PA := (aCalcVBPBL pb A).2) (fun i x hx => (aCalcVBPBL_mem hA hx).2 i)
        (by simpa [zero_add, one_mul] using hpb.c_mem k) lOne_mem
        (fun x hx => by
          simpa [zero_add, one_mul] using siMem_ziInfL (hpb.c_mem k) (sBoxOk_delta_bound hpb hx k))
    have hy2t := hmul_y 2 ht
    have hM := aAddL_encl hM0 (aMulKL_encl hy2t (siMem_packQR56K aDih))
    have hy3M := hmul_y 3 hM
    have hy12 : AEncl bp (fun x => x 1 * x 2)
        (mkY12 pb.c.c1 pb.c.c2 (ziInfL pb.c.c1 pb.w.w1) (ziInfL pb.c.c2 pb.w.w2)) := by
      have hyc := hpb.c_mem
      have hp1 : ∀ i x, partial1 i (fun y : Fin 6 → ℝ => y 1 * y 2) x =
          if i = 1 then x 2 else if i = 2 then x 1 else 0 := fun i x => by
        rw [partial1_mul ((contDiffCoord6Lp 1).contDiffAt.of_le (by norm_num))
          ((contDiffCoord6Lp 2).contDiffAt.of_le (by norm_num)),
            partial1Coord6, partial1Coord6]
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_one, mul_zero, add_zero, zero_add]
      refine ⟨hvp, fun x _ => (contDiffCoord6Lp 1).contDiffAt.mul (contDiffCoord6Lp
        2).contDiffAt,
        siMemMul56K (hyc 1) (hyc 2), fun i => by
          rw [hp1 i]; fin_cases i <;> simp only [afgGet, mkY12, ajFrom3, Fin.isValue] <;>
            first | exact siMem_zero | exact hyc 2 | exact hyc 1,
        fun i j ξ _ => by
          rw [partial2_mul (contDiffCoord6Lp 1).contDiffAt (contDiffCoord6Lp 2).contDiffAt,
              partial1Coord6, partial1Coord6, partial1Coord6, partial1Coord6, partial2Coord6,
                partial2Coord6]
          match i, j with
          | 1, 2 | 2, 1 => exact siMem_eq_r lOne_mem (by simp only [Fin.isValue, Fin.reduceEq,
            ↓reduceIte, mul_one, mul_zero, add_zero, zero_add])
          | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
          | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 5, 0
          | 1, 1 | 2, 2 | 1, 3 | 1, 4 | 1, 5 | 2, 3 | 2, 4 | 2, 5
          | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
          | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => exact siMem_eq_r siMem_zero (by simp only
            [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero])⟩
    have hct := aMulKL_encl (hmul (hmul hy12 hu) hsD) (siMem_packQR56K cLin)
    have hraw := aAddL_encl hy3M hct
    have hcRne : (qrToQ cLin : ℝ) ≠ 0 := by
      rw [qrToQ_real_lp]; exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
    have hraw' : AEncl bp (fun x => cleanDerivLinCore (qrToQ cLin : ℝ) (rho (x 0)) (rho (x 1) +
      (qrToQ aDih : ℝ)) (rho (x 2))
        (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) _ :=
      aEncl_of_ev hraw fun x _ => Filter.Eventually.of_forall fun y => by
        simp only [Fin.val_one, show (1 + 3 : Nat) = 4 from rfl, cleanDerivLinCore, mPolyCore,
          upsX, ← dXPartY_eq_dX4_4, deltaXY, deltaY, hcRne, ↓reduceIte]
        ring
    have hunp := aEncl_unpermCyc 2 hv hraw'
    have hfeq : (fun x => cleanDerivLinCore (qrToQ cLin : ℝ) (rho (x (cycEquiv 2 0))) (rho (x
      (cycEquiv 2 1)) + (qrToQ aDih : ℝ)) (rho (x (cycEquiv 2 2)))
        (x (cycEquiv 2 0)) (x (cycEquiv 2 1)) (x (cycEquiv 2 2)) (x (cycEquiv 2 3)) (x (cycEquiv 2
          4)) (x (cycEquiv 2 5))) =
        cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ aDih : ℝ) := by
      funext x; unfold cleanDerivLinTarget; simp only [cycEquiv, Equiv.coe_fn_mk, Fin.isValue, show
        (2 : Fin 3).val = 2 from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hfeq] at hunp
    exact hunp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hok

private theorem pin_y5_lin2 {aDih cLin : QR} {aR cR : ℝ}
    (haR : (qrToQ aDih : ℝ) = aR) (hcR : (qrToQ cLin : ℝ) = cR) (hcne : cLin.n ≠ 0)
    {y0 y1 y2 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkTree2B (evalCleanDerivLin2AJ cLin aDih) boxPin3 t = true) :
    taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 + cR * 2 ≤
      taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 + cR * y5 := by
  have hpos := checkTree2B_sound
    (fun sig sq _ _ _ hv ho => evalCleanDerivLin2AJ_encl cLin aDih sig sq hv hcne ho)
    t boxPin3 (fun _ hx => hx) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by
    norm_num⟩
  have hderiv : ∀ c ∈ Set.Icc (2 : ℝ) (63 / 25),
      HasDerivAt (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4 q + cR *
        q)
        (c * mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4 /
          (y0 * y1 * upsX (y0 * y0) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4))
            + cR) c := by
    intro c hc
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hc
    exact (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by
      linarith) (by linarith [hc.1]) hd hu1).add
      (by simpa using (hasDerivAt_id c).const_mul cR)
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4 q
    + cR * q)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (hderiv c hc).continuousAt.continuousWithinAt)
      (fun c hc => (hderiv c (interior_subset hc)).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    rw [(hderiv c hcI).deriv]
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hcI
    have hD' : deltaY y2 y0 y1 c (63 / 25) y4 = deltaY y0 y1 y2 (63 / 25) y4 c := by
      unfold deltaY deltaX
      ring
    have hsd : 0 < Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4) :=
      Real.sqrt_pos.mpr (by rwa [hD'])
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hden : 0 < y0 * y1 * upsX (y0 * y0) (y1 * y1) (c * c) * Real.sqrt (deltaY y2 y0 y1 c (63 /
      25) y4) := by
      positivity
    have hmem : (tBox boxPin3).mem (vec6 y0 y1 y2 (63 / 25) y4 c) := fun i => by
      match i with
      | 0 => simp only [boxPin3, tBox, vec6, qr2_val, qr252_val]; exact h0
      | 1 => simp only [boxPin3, tBox, vec6, qr2_val, qr252_val]; exact h1
      | 2 => simp only [boxPin3, tBox, vec6, qr2_val, qr252_val]; exact h2
      | 3 => simp only [boxPin3, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin3, tBox, vec6, qr252_val, qrS8_val]; exact h4
      | 5 => simp only [boxPin3, tBox, vec6, qr2_val, qr252_val]; exact hcI
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) y4 c) hmem
    have hcRne : cR ≠ 0 := by
      rw [← hcR, qrToQ_eq_real]
      exact div_ne_zero (by exact_mod_cast hcne) (by positivity)
    simp only [cleanDerivLinTarget, cleanDerivLinCore, Bool.false_eq_true, ↓reduceIte, haR, hcR,
      hcRne, vec6] at hp
    rw [div_add' _ _ _ (ne_of_gt hden)]
    exact div_nonneg (by linarith only [hp]) (le_of_lt hden)
  exact hmono ⟨le_rfl, by norm_num⟩ h5 h5.1

private theorem pin_y5_pure {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 2 false aDih] none [] boxPin3
      t = true) :
    taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 ≤
      taum y0 y1 y2 (63 / 25) y4 y5 + aR * dihY y0 y1 y2 (63 / 25) y4 y5 := by
  have hpos := cleanDeriv_pos_of_treeOK 2 false aDih none boxPin3 [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inl rfl))
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by
    norm_num⟩
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) y4 q + aR * dihY y0 y1 y2 (63 / 25) y4
    q)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith)
        (by linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 h3p h4 hc).1 (geom_of_2B h0 h1 h2 h3p h4
          hc).2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith)
        (by linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 h3p h4 (interior_subset hc)).1 (geom_of_2B h0 h1 h2 h3p h4
          (interior_subset hc)).2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, hu1, _, _, _⟩ := geom_of_2B h0 h1 h2 h3p h4 hcI
    rw [(taumCombo_hasDerivAt_y6_M aR y0 y1 y2 (63 / 25) y4 c (by linarith) (by linarith) (by
      linarith) (by linarith [hcI.1]) hd hu1).deriv]
    have hmem : (tBox boxPin3).mem (vec6 y0 y1 y2 (63 / 25) y4 c) := fun i => by
      fin_cases i <;> (dsimp [boxPin3, tBox, vec6]; simp only [qrToQ_def]; norm_num) <;>
        first | exact h0 | exact h1 | exact h2 | exact h4 | exact hcI
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) y4 c) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    have hx1 : xrr y0 y2 y4 = xrr y2 y0 y4 := by unfold xrr; ring
    have hx2 : xrr y1 y2 (63 / 25) = xrr y2 y1 (63 / 25) := by unfold xrr; ring
    rw [hx2, hx1] at hp
    rw [num1_eq_32_mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4
      (ne_of_gt hy2p) (ne_of_gt hy0p) (ne_of_gt hy1p)] at hp
    have hden_n : 0 < y2 * (y0 * y0 * y0) * (y1 * y1 * y1) := by positivity
    have hM : 0 < mPolyCore (rho y2) (rho y0 + aR) (rho y1) y2 y0 y1 c (63 / 25) y4 := by
      have h1' := (div_pos_iff_of_pos_right hden_n).mp hp
      linarith
    have hD' : deltaY y2 y0 y1 c (63 / 25) y4 = deltaY y0 y1 y2 (63 / 25) y4 c := by
      unfold deltaY deltaX
      ring
    have hsd : 0 < Real.sqrt (deltaY y2 y0 y1 c (63 / 25) y4) := Real.sqrt_pos.mpr (by rwa [hD'])
    have hcpos : 0 < c := by linarith [hcI.1]
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h5 h5.1

private theorem pin_y4_pure {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {y0 y1 y2 y4 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    {t : LpTreeL2Plus} (hchk : checkLpTreeFlat56 [mkCleanDerivAdapter 1 false aDih] none [] boxPin35
      t = true) :
    taum y0 y1 y2 (63 / 25) (63 / 25) 2 + aR * dihY y0 y1 y2 (63 / 25) (63 / 25) 2 ≤
      taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 := by
  have hpos := cleanDeriv_pos_of_treeOK 1 false aDih none boxPin35 [] t
    (fun x hx i => by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := box_mem_2B x hx (Or.inr (Or.inr (Or.inl rfl)))
      match i with
      | ⟨0, _⟩ => change 0 < x 0; linarith [b0.1] | ⟨1, _⟩ => change 0 < x 1; linarith [b1.1]
      | ⟨2, _⟩ => change 0 < x 2; linarith [b2.1] | ⟨3, _⟩ => change 0 < x 3; linarith [b3.1]
      | ⟨4, _⟩ => change 0 < x 4; linarith [b4.1] | ⟨5, _⟩ => change 0 < x 5; linarith [b5.1]) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by
    norm_num⟩
  have h5p : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  have hmono : MonotoneOn (fun q => taum y0 y1 y2 (63 / 25) q 2 + aR * dihY y0 y1 y2 (63 / 25) q 2)
      (Set.Icc (63 / 25) (2828427124747 / 1000000000000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => (taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith)
        (by linarith) (by linarith [hc.1])
        (geom_of_2B h0 h1 h2 h3p hc h5p).1 (geom_of_2B h0 h1 h2 h3p hc
          h5p).2.2.2.1).continuousAt.continuousWithinAt)
      (fun c hc => (taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith)
        (by linarith) (by linarith [(interior_subset hc).1])
        (geom_of_2B h0 h1 h2 h3p (interior_subset hc) h5p).1 (geom_of_2B h0 h1 h2 h3p
          (interior_subset hc) h5p).2.2.2.1).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, _, _, hu3, _⟩ := geom_of_2B h0 h1 h2 h3p hcI h5p
    rw [(taumCombo_hasDerivAt_y5_M aR y0 y1 y2 (63 / 25) c 2 (by linarith) (by linarith) (by
      linarith) (by linarith [hcI.1]) hd hu3).deriv]
    have hmem : (tBox boxPin35).mem (vec6 y0 y1 y2 (63 / 25) c 2) := fun i => by
      match i with
      | 0 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact h0
      | 1 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact h1
      | 2 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact h2
      | 3 => simp only [boxPin35, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin35, tBox, vec6, qr252_val, qrS8_val]; exact hcI
      | 5 => simp only [boxPin35, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
    have hp := hpos (vec6 y0 y1 y2 (63 / 25) c 2) hmem (by simp) trivial
    simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    dsimp only [Fin.val_one] at hp
    have hy0p : 0 < y0 := by linarith
    have hy1p : 0 < y1 := by linarith
    have hy2p : 0 < y2 := by linarith
    have hx1 : xrr y0 y2 c = xrr y2 y0 c := by unfold xrr; ring
    have hx2 : xrr y0 y1 2 = xrr y1 y0 2 := by unfold xrr; ring
    rw [hx1, hx2] at hp
    rw [num1_eq_32_mPolyCore (rho y1) (rho y2) (rho y0 + aR) y1 y2 y0 c 2 (63 / 25) (ne_of_gt hy1p)
      (ne_of_gt hy2p) (ne_of_gt hy0p)] at hp
    have hden_n : 0 < y1 * (y2 * y2 * y2) * (y0 * y0 * y0) := by positivity
    have hM : 0 < mPolyCore (rho y1) (rho y2) (rho y0 + aR) y1 y2 y0 c 2 (63 / 25) := by
      have h1' := (div_pos_iff_of_pos_right hden_n).mp hp
      linarith
    have hD' : deltaY y1 y2 y0 c 2 (63 / 25) = deltaY y0 y1 y2 (63 / 25) c 2 := by
      unfold deltaY deltaX
      ring
    have hU' : upsX (y2 * y2) (y0 * y0) (c * c) = upsX (y0 * y0) (y2 * y2) (c * c) := by
      unfold upsX
      ring
    have hsd : 0 < Real.sqrt (deltaY y1 y2 y0 c 2 (63 / 25)) := Real.sqrt_pos.mpr (by rwa [hD'])
    have hcpos : 0 < c := by linarith [hcI.1]
    have hUpos : 0 < upsX (y2 * y2) (y0 * y0) (c * c) := by rwa [hU']
    exact le_of_lt (by positivity)
  exact hmono ⟨le_rfl, by norm_num⟩ h4 h4.1

private theorem pin_y0_dirty {aDih : QR} {aR : ℝ} (haR : (qrToQ aDih : ℝ) = aR)
    {b : CBox6} (hb : b = boxPin35 ∨ b = boxPin345)
    {y0 y1 y2 y4 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h4b : b = boxPin345 → y4 = 63 / 25)
    {t : LpTreeL2Plus}
    (hchk : checkTree2B (evalDirtyDeriv0AJ aDih) b t = true) :
    taum 2 y1 y2 (63 / 25) y4 2 + aR * dihY 2 y1 y2 (63 / 25) y4 2 ≤
      taum y0 y1 y2 (63 / 25) y4 2 + aR * dihY y0 y1 y2 (63 / 25) y4 2 := by
  have hpos := checkTree2B_sound (fun sig sq cur _ hsub hv ho =>
    evalDirtyDeriv0AJ_encl aDih sig sq hv (fun x hx => by
      obtain ⟨b0, _, _, _, _, _⟩ := box_mem_2B x (hsub x hx) (Or.inr (Or.inr hb)); linarith [b0.1])
        ho)
    t b (fun _ hx => hx) hchk
  have h3p : (63 / 25 : ℝ) ≤ 63 / 25 ∧ (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := ⟨le_rfl, by
    norm_num⟩
  have h5p : (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 63 / 25 := ⟨le_rfl, by norm_num⟩
  have hmono : MonotoneOn (fun c => taum c y1 y2 (63 / 25) y4 2 + aR * dihY c y1 y2 (63 / 25) y4 2)
      (Set.Icc 2 (63 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun c hc => by
        obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hc h1 h2 h3p h4 h5p
        exact (taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hc.1]) (by
          linarith) (by linarith) hd hu1 hu3).continuousAt.continuousWithinAt)
      (fun c hc => by
        have hcI := interior_subset hc
        obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hcI h1 h2 h3p h4 h5p
        exact (taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hcI.1]) (by
          linarith) (by linarith) hd hu1 hu3).differentiableAt.differentiableWithinAt)
      (fun c hc => ?_)
    have hcI := interior_subset hc
    obtain ⟨hd, hu1, _, hu3, _⟩ := geom_of_2B hcI h1 h2 h3p h4 h5p
    rw [(taumCombo_hasDerivAt_y1_alg aR c y1 y2 (63 / 25) y4 2 (by linarith [hcI.1]) (by linarith)
      (by linarith) hd hu1 hu3).deriv]
    have hmem : (tBox b).mem (vec6 c y1 y2 (63 / 25) y4 2) := by
      rcases hb with rfl | rfl
      · intro i; match i with
        | 0 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hcI
        | 1 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact h1
        | 2 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact h2
        | 3 => simp only [boxPin35, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
        | 4 => simp only [boxPin35, tBox, vec6, qr252_val, qrS8_val]; exact h4
        | 5 => simp only [boxPin35, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
      · have hy4eq := h4b rfl
        subst hy4eq
        intro i; match i with
        | 0 => simp only [boxPin345, tBox, vec6, qr2_val, qr252_val]; exact hcI
        | 1 => simp only [boxPin345, tBox, vec6, qr2_val, qr252_val]; exact h1
        | 2 => simp only [boxPin345, tBox, vec6, qr2_val, qr252_val]; exact h2
        | 3 => simp only [boxPin345, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
        | 4 => simp only [boxPin345, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
        | 5 => simp only [boxPin345, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
    have hp := hpos (vec6 c y1 y2 (63 / 25) y4 2) hmem
    simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, haR, vec6] at hp
    exact le_of_lt hp
  exact hmono ⟨le_rfl, by norm_num⟩ h0 h0.1

private theorem euler_pos_2B (aDih c0 : QR) (cy : Fin 6 → QR) (b : CBox6) (t : LpTreeL2Plus)
    (hb : b = boxPin035 ∨ b = boxPin35 ∨ b = boxPin0345)
    (hchk : checkTree2B (evalEulerTaumAAJ aDih c0 cy) b t = true) :
    ∀ x, (tBox b).mem x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have hb_mem : ∀ x, (tBox b).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (63 / 25 ≤ x 3 ∧ x 3 ≤ 2828427124747 / 1000000000000) ∧
      (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧
      (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
    intro x hx
    have hi := fun i : Fin 6 => hx i
    have h2_252 : (2 : ℝ) ≤ 63 / 25 := by norm_num
    have h252_8 : (63 / 25 : ℝ) ≤ 2828427124747 / 1000000000000 := by norm_num
    rcases hb with rfl | rfl | rfl <;>
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hi 0; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr2_val, qr252_val]
        at h
        exact ⟨h.1, le_trans h.2 (by first | exact le_rfl | exact h2_252)⟩
      · have h := hi 1; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr2_val, qr252_val]
        at h; exact h
      · have h := hi 2; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr2_val, qr252_val]
        at h; exact h
      · have h := hi 3; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr252_val] at h
        exact ⟨h.1, le_trans h.2 h252_8⟩
      · have h := hi 4; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr252_val, qrS8_val]
        at h
        exact ⟨h.1, le_trans h.2 (by first | exact le_rfl | exact h252_8)⟩
      · have h := hi 5; simp only [boxPin035, boxPin35, boxPin0345, tBox, vec6, qr2_val] at h
        exact ⟨h.1, le_trans h.2 h2_252⟩
  have hg : ∀ x, (tBox b).mem x →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ∧
      0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ∧
      0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) ∧
      0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb_mem x hx
    exact geom_of_2B h0 h1 h2 h3 h4 h5
  exact checkTree2B_sound (fun sig sq _ _ hsub hv ho =>
    evalEulerTaumAAJ_encl aDih c0 cy sig sq hv
      (fun x hx => by obtain ⟨h0, h1, h2, _, _, _⟩ := hb_mem x (hsub x hx); exact ⟨by linarith
        [h0.1], by linarith [h1.1], by linarith [h2.1]⟩)
      (fun x hx => (hg x (hsub x hx)).2.1)
      (fun x hx => (hg x (hsub x hx)).2.2.1)
      (fun x hx => (hg x (hsub x hx)).2.2.2.1)
      (fun x hx => (hg x (hsub x hx)).2.2.2.2) ho)
    t b (fun _ hx => hx) hchk

theorem pent2B_b1 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (107 / 250 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-525753 / 6250000) + (-11907 / 125000) * y0 + (57 / 1000) * y1 +
      (-4457 / 125000) * y2 + (-3689 / 31250) * y4 + (-93 / 1000) * y5 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith,
    le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith,
    le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB1) (aR := 107 / 250) qr107_val hb0 hb1 hb2 hb3 hb4 hb5 cert_b1_d3
  have hp5 := pin_y5_pure (aDih := aB1) (aR := 107 / 250) qr107_val hb0 hb1 hb2 hb4 hb5 cert_b1_d5
  have hp0 := pin_y0_dirty (aDih := aB1) (aR := 107 / 250) qr107_val (Or.inl rfl) hb0 hb1 hb2 hb4
    (fun h => absurd (congrArg (fun bb => (bb.hi 4).n) h) (by decide)) cert_b1_d0
  have hmain := euler_pos_2B aB1 cB1d cyB1d boxPin035 treeB1Main (Or.inl rfl) cert_b1_main
    (vec6 2 y1 y2 (63 / 25) y4 2) fun i => by
      match i with
      | 0 => simp only [boxPin035, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
      | 1 => simp only [boxPin035, tBox, vec6, qr2_val, qr252_val]; exact hb1
      | 2 => simp only [boxPin035, tBox, vec6, qr2_val, qr252_val]; exact hb2
      | 3 => simp only [boxPin035, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin035, tBox, vec6, qr252_val, qrS8_val]; exact hb4
      | 5 => simp only [boxPin035, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB1, cB1d, cyB1d, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith only [hmain, hp3, hp5, hp0, hb0.2, hb5.2]

theorem pent2B_b2 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (143 / 500 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (381631 / 25000000) + (-19593 / 250000) * y0 + (1791 / 125000) * y2 +
      (-1843 / 31250) * y4 + (-3 / 20) * y5 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith,
    le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith,
    le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB2) (aR := 143 / 500) qr143_val hb0 hb1 hb2 hb3 hb4 hb5 cert_b2_d3
  have hp5 := pin_y5_lin2 (aDih := aB2) (cLin := ⟨-3, 39⟩) (aR := 143 / 500) (cR := -3 / 40)
    qr143_val (by simp only [qrToQ_def]; norm_num) (by decide) hb0 hb1 hb2 hb4 hb5 cert_b2_d5
  have hmain := euler_pos_2B aB2 cB2d cyB2d boxPin35 treeB2Main (Or.inr (Or.inl rfl)) cert_b2_main
    (vec6 y0 y1 y2 (63 / 25) y4 2) fun i => by
      match i with
      | 0 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb0
      | 1 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb1
      | 2 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb2
      | 3 => simp only [boxPin35, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin35, tBox, vec6, qr252_val, qrS8_val]; exact hb4
      | 5 => simp only [boxPin35, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB2, cB2d, cyB2d, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith only [hmain, hp3, hp5, hb5.2]

theorem pent2B_b3 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (313 / 500 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-14361729 / 25000000) + (59737 / 250000) * y0 + (-13169 / 125000) * y2 +
      (-6263 / 31250) * y4 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith,
    le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith,
    le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB3) (aR := 313 / 500) qr313_val hb0 hb1 hb2 hb3 hb4 hb5 cert_b3_d3
  have hp5 := pin_y5_pure (aDih := aB3) (aR := 313 / 500) qr313_val hb0 hb1 hb2 hb4 hb5 cert_b3_d5
  have hmain := euler_pos_2B aB3 cB3 cyB3 boxPin35 treeB3Main (Or.inr (Or.inl rfl)) cert_b3_main
    (vec6 y0 y1 y2 (63 / 25) y4 2) fun i => by
      match i with
      | 0 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb0
      | 1 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb1
      | 2 => simp only [boxPin35, tBox, vec6, qr2_val, qr252_val]; exact hb2
      | 3 => simp only [boxPin35, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin35, tBox, vec6, qr252_val, qrS8_val]; exact hb4
      | 5 => simp only [boxPin35, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB3, cB3, cyB3, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith only [hmain, hp3, hp5]

theorem pent2B_b4 {y0 y1 y2 y3 y4 y5 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 2.52) (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2.52 ≤ y3 ∧ y3 ≤ sqrt8) (h4 : 2.52 ≤ y4 ∧ y4 ≤ sqrt8) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) :
    0 < taum y0 y1 y2 y3 y4 y5 + (39 / 250 : ℝ) * dihY y0 y1 y2 y3 y4 y5 +
      (-2755269 / 3125000) + (4559 / 31250) * y0 + (7511 / 125000) * y2 +
      (-153 / 31250) * y4 := by
  have hb0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25 := by norm_num at h0 ⊢; exact h0
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := by norm_num at h1 ⊢; exact h1
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := by norm_num at h2 ⊢; exact h2
  have hb3 : 63 / 25 ≤ y3 ∧ y3 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h3 ⊢; linarith,
    le_trans h3.2 s8_le_hi⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000 := ⟨by norm_num at h4 ⊢; linarith,
    le_trans h4.2 s8_le_hi⟩
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := by norm_num at h5 ⊢; exact h5
  have hp3 := pin_y3 (aDih := aB4) (aR := 39 / 250) qr39_val hb0 hb1 hb2 hb3 hb4 hb5 cert_b4_d3
  have hp5 := pin_y5_pure (aDih := aB4) (aR := 39 / 250) qr39_val hb0 hb1 hb2 hb4 hb5 cert_b4_d5
  have hp4 := pin_y4_pure (aDih := aB4) (aR := 39 / 250) qr39_val hb0 hb1 hb2 hb4 cert_b4_d4
  have hp0 := pin_y0_dirty (aDih := aB4) (aR := 39 / 250) qr39_val (Or.inr rfl) hb0 hb1 hb2 ⟨le_rfl,
    by norm_num⟩ (fun _ => rfl) cert_b4_d0
  have hmain := euler_pos_2B aB4 cB4d cyZero boxPin0345 treeB4Main (Or.inr (Or.inr rfl))
    cert_b4_main
    (vec6 2 y1 y2 (63 / 25) (63 / 25) 2) fun i => by
      match i with
      | 0 => simp only [boxPin0345, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
      | 1 => simp only [boxPin0345, tBox, vec6, qr2_val, qr252_val]; exact hb1
      | 2 => simp only [boxPin0345, tBox, vec6, qr2_val, qr252_val]; exact hb2
      | 3 => simp only [boxPin0345, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 4 => simp only [boxPin0345, tBox, vec6, qr252_val]; exact ⟨le_rfl, le_rfl⟩
      | 5 => simp only [boxPin0345, tBox, vec6, qr2_val]; exact ⟨le_rfl, le_rfl⟩
  simp only [eulerTaumTarget, Fin.sum_univ_six, aB4, cB4d, cyZero, vec6, qrToQ_def] at hmain
  norm_num at hmain; linarith only [hmain, hp3, hp5, hp4, hp0, hb0.1, hb2.1, hb4.2]

end Kepler.Text.Tame.Tight.Pent2BClose
