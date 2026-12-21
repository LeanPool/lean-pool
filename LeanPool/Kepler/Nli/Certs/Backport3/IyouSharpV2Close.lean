/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Banks.Tsk.IyouSharpV2
public import LeanPool.Kepler.Nli.Certs.Backport3.IyouAnalyticCert
public import LeanPool.Kepler.Nli.Certs.Backport3.IyouAnalyticSound

/-!
# Iyou Sharp V2Close

Kepler.Nli.Backport3.IyouSharpV2Close — Zero-Legacy `AnalyticBase56` Closure of
`bank_TSKAJXYIYOUOBFsharpv2` (`nliTskIYOUOBFsharpv2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Backport3.IyouSharpV2Close

open Kepler.Text
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.Engines.LpCompact.V2Sound (qrToQ boxMemV2)
open Kepler.Nli.Backport3.IyouAnalytic
open Kepler.Nli.Backport3.IyouAnalyticCert


/-! ## 1. Elementary Algebraic, Trigonometric & Constant Helpers -/

private theorem le_mul_self_of_le {a y : ℝ} (ha : 0 ≤ a) (h : a ≤ y) : a * a ≤ y * y :=
  mul_le_mul h h ha (le_trans ha h)

private theorem mul_self_le_of_le {y b : ℝ} (hy : 0 ≤ y) (h : y ≤ b) : y * y ≤ b * b :=
  mul_le_mul h h hy (le_trans hy h)

private theorem sqrt8_eq_two_sqrt2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem c1_iyou_eq : c1_iyou = 2 * mm1 / Real.pi := by unfold c1_iyou mm1 tau0; ring

private theorem c2_iyou_eq : c2_iyou = 8 * mm2 / Real.pi := by
  unfold c2_iyou mm2 tau0; rw [sqrt8_eq_two_sqrt2]; simp only [div_eq_mul_inv, mul_inv]; ring

private theorem c2_iyou_pos : (0 : ℝ) < c2_iyou := by
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have hsol1 := Kepler.Nli.Engines.OxCompact.sol0_bounds_real.1
  have hsol2 := Kepler.Nli.Engines.OxCompact.sol0_bounds_real.2
  push_cast at hsol1 hsol2
  have htau : (0 : ℝ) < tau0 := by unfold tau0; linarith
  have hmm2 : (0 : ℝ) < mm2 := by unfold mm2; exact div_pos (mul_pos (by linarith)
    (Real.sqrt_pos.mpr (by norm_num))) (by linarith)
  rw [c2_iyou_eq]; exact div_pos (by linarith) Real.pi_pos

private theorem sqrt8_le_hi : Real.sqrt 8 ≤ (2828427124747 : ℝ) / 10 ^ 12 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem two_hminus_le_hi : 2 * hminus ≤ (15397 : ℝ) / 6250 := by
  have h := nb17_two_hminus_bounds.2; norm_num at h ⊢; linarith

private theorem lmfun_eq_zero_of_ge {y : ℝ} (h : 2 * hplus ≤ y) : lmfun (y / 2) = 0 := by
  unfold lmfun; simp [not_le.mpr (iys_y1_div2_gt_h0 h)]

private theorem lmfun_eq_lin_of_le {y : ℝ} (h : y ≤ 2 * hminus) :
    lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
  have hle := (iys_y4_div2_lt_h0 h).le
  unfold lmfun; rw [ite_eq_left_iff.mpr fun hn => absurd hle hn, show h0 = (1.26 : ℝ) from rfl];
    ring

private theorem lmfun_one_eq : lmfun (2 / 2 : ℝ) = 1 := by
  unfold lmfun; norm_num [show h0 = (1.26 : ℝ) from rfl]

private theorem atn2_eq_arctan_of_pos {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2; by_cases h1 : |B| < A
  · simp [h1]
  · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < B
    · simp only [h2, ↓reduceIte, show A / B = (B / A)⁻¹ by field_simp [ne_of_gt hA, ne_of_gt h2],
        Real.arctan_inv_of_pos (div_pos h2 hA)]; ring
    · simp only [h2, ↓reduceIte]; by_cases h3 : B < 0
      · simp only [h3, ↓reduceIte, show A / B = (B / A)⁻¹ by field_simp [ne_of_gt hA, ne_of_lt h3],
          Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hA)]; ring
      · have hB0 : B = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
        subst hB0; exact absurd (by simpa using hA) h1

private theorem half_angle_arctan {u R : ℝ} (hR : 0 < R) (hR2 : R ^ 2 = 1 + u ^ 2) :
    Real.arctan u = 2 * Real.arctan (u * (1 + R)⁻¹) := by
  set v := u * (1 + R)⁻¹
  have h1R : (0 : ℝ) < 1 + R := by linarith
  have hvv : v * v < 1 := by
    rw [show v * v = (R - 1) / (R + 1) by simp only [v]; field_simp [ne_of_gt h1R]; nlinarith [hR2],
        div_lt_one (by linarith)]; linarith
  have hadd := Real.arctan_add hvv
  have hfrac : (v + v) / (1 - v * v) = u := by
    have hden : (1 + R) ^ 2 - u ^ 2 ≠ 0 := by nlinarith [hR2]
    rw [show (v + v) / (1 - v * v) = 2 * u * (1 + R) / ((1 + R) ^ 2 - u ^ 2) by
          simp only [v]; field_simp [ne_of_gt h1R, hden]; ring, div_eq_iff hden]
    linear_combination -u * hR2
  rw [hfrac] at hadd; linarith

private theorem arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hsub : ∀ t, HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
    fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn (fun s => s - Real.arctan s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (continuous_id.sub
      Real.continuous_arctan).continuousOn
      (fun t _ => (hsub t).differentiableAt.differentiableWithinAt) fun t _ => by
        rw [(hsub t).deriv, one_div]; linarith [inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ 1 +
          t ^ 2)]
  have h0 := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx; simp only [Real.arctan_zero, sub_zero] at h0;
    linarith

private theorem sqrt_sq_mul {c d : ℝ} (hc : 0 ≤ c) {v : ℝ} (hv : v = c ^ 2 * d) :
    Real.sqrt v = c * Real.sqrt d := by
  rw [hv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

private theorem dihY_eq_of_poly {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    (h1 : a1 * a1 * deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
          b1 * b1 * deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6))
    (h2 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
          deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6)) :
    dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
  unfold dihY dihXf; rw [show 4 * (a1 * a1) * deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 *
    a5) (a6 * a6) =
    4 * (b1 * b1) * deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) by
      linear_combination 4 * h1, h2]

private theorem box_mem_mk6 {box : CBox6} {y1 y2 y3 y4 y5 y6 : ℝ}
    (h0 : (qrToQ (box.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (box.hi 0) : ℝ))
    (h1 : (qrToQ (box.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (box.hi 1) : ℝ))
    (h2 : (qrToQ (box.lo 2) : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ (box.hi 2) : ℝ))
    (h3 : (qrToQ (box.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (box.hi 3) : ℝ))
    (h4 : (qrToQ (box.lo 4) : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ (box.hi 4) : ℝ))
    (h5 : (qrToQ (box.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (box.hi 5) : ℝ)) :
    boxMemV2 box ![y1, y2, y3, y4, y5, y6] := fun i => by fin_cases i <;> assumption

/-! ## 2. Slice Identity (`hL1` and `hL23`) -/

private theorem dihY_slice_axis {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsq_pos : 0 < 16 - a * a - b * b) :
    dihY a 2 2 b 2 2 =
      Real.pi / 2 - 2 * Real.arctan ((16 - a * a - b * b - b * b) *
        (2 * (b * Real.sqrt (16 - a * a - b * b)) + (16 - a * a))⁻¹) := by
  set xa := a * a; set xb := b * b; set sq := Real.sqrt (16 - xa - xb)
  have hsqR : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hsq2 : sq ^ 2 = 16 - xa - xb := Real.sq_sqrt hsq_pos.le
  have hm16 : 0 < 16 - xa := by nlinarith [mul_pos hb hb]
  have hA : Real.sqrt (4 * xa * deltaX xa 4 4 xb 4 4) = 2 * xa * b * sq :=
    sqrt_sq_mul (by positivity) (by unfold deltaX; ring)
  have hd4 : deltaX4 xa 4 4 xb 4 4 = xa * (16 - xa - 2 * xb) := by unfold deltaX4; ring
  unfold dihY dihXf
  rw [show (2 : ℝ) * 2 = 4 by norm_num, hA, hd4, atn2_eq_arctan_of_pos (by positivity)]
  rw [show -(xa * (16 - xa - 2 * xb)) / (2 * xa * b * sq) = -((16 - xa - 2 * xb) / (2 * b * sq)) by
        field_simp [show xa ≠ 0 by positivity, ne_of_gt hsqR], Real.arctan_neg,
      half_angle_arctan (R := (16 - xa) / (2 * b * sq)) (div_pos hm16 (by positivity)) (by
        field_simp [ne_of_gt hsqR]; rw [hsq2]; ring),
      show (16 - xa - 2 * xb) / (2 * b * sq) * (1 + (16 - xa) / (2 * b * sq))⁻¹ =
        (16 - xa - xb - xb) * (2 * (b * sq) + (16 - xa))⁻¹ by
        field_simp [show 2 * b * sq ≠ 0 by positivity, show 2 * (b * sq) + (16 - xa) ≠ 0 by
          positivity]; ring]
  ring

private theorem gamma4_slice_eq {y1 y4 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ Real.sqrt 8) (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2 * hminus) :
    gamma4fgcy y1 2 2 y4 2 2 lmfun = target_hSlice ![y1, 2, 2, y4, 2, 2] := by
  have hy1lo := iys_y1_ge y1 h1; have hy4hi := iys_y4_le_2464 h4'
  have hx1_le8 : y1 * y1 ≤ 8 := by have := mul_self_le_mul_self (by linarith) h1'; rwa
    [Real.mul_self_sqrt (by norm_num)] at this
  set x1 := y1 * y1; set x4 := y4 * y4; set sq := Real.sqrt (16 - x1 - x4)
  have hx4_le : x4 ≤ 2.464 * 2.464 := mul_self_le_of_le (by linarith) hy4hi
  have hsq_pos : 0 < 16 - x1 - x4 := by linarith
  have hm16x1 : 0 < 16 - x1 := by linarith
  have hm16x4 : 0 < 16 - x4 := by linarith
  have hsqR : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hsq2 : sq ^ 2 = 16 - x1 - x4 := Real.sq_sqrt hsq_pos.le
  have hdih1 := dihY_slice_axis (by linarith) (by linarith) hsq_pos
  have hdih4 : dihY y4 2 2 y1 2 2 =
      Real.pi / 2 - 2 * Real.arctan ((16 - x1 - x4 - x1) * (2 * (y1 * sq) + (16 - x4))⁻¹) := by
    have h := dihY_slice_axis (a := y4) (b := y1) (by linarith) (by linarith) (by linarith : 0 < 16
      - x4 - x1)
    rw [show 16 - y4 * y4 - y1 * y1 = 16 - x1 - x4 by dsimp [x1, x4]; ring] at h
    simpa only [show 16 - x1 - x4 - x1 = 16 - x1 - x4 - y1 * y1 from rfl, show 16 - y4 * y4 = 16 -
      x4 from rfl] using h
  have hdih2 : dihY 2 2 y1 2 2 y4 =
      Real.pi / 2 - 2 * Real.arctan (y1 * y4 * (4 * sq + Real.sqrt ((16 - x1) * (16 - x4)))⁻¹) := by
    set sq14 := Real.sqrt ((16 - x1) * (16 - x4))
    have hsq14_pos : 0 < sq14 := Real.sqrt_pos.mpr (mul_pos hm16x1 hm16x4)
    have hsq14_2 : sq14 ^ 2 = (16 - x1) * (16 - x4) := Real.sq_sqrt (mul_pos hm16x1 hm16x4).le
    have hA : Real.sqrt (4 * 4 * deltaX 4 4 x1 4 4 x4) = 4 * y1 * y4 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; ring)
    unfold dihY dihXf
    have hdelta4 : deltaX4 4 4 x1 4 4 x4 = x1 * x4 := by unfold deltaX4; ring
    rw [show (2 : ℝ) * 2 = 4 by norm_num, hA, hdelta4,
        atn2_eq_arctan_of_pos (by positivity),
        show -(x1 * x4) / (4 * y1 * y4 * sq) = -(y1 * y4 / (4 * sq)) by
          field_simp [show y1 ≠ 0 by linarith, show y4 ≠ 0 by linarith, ne_of_gt hsqR]; ring,
        Real.arctan_neg,
        half_angle_arctan (R := sq14 / (4 * sq)) (div_pos hsq14_pos (by positivity)) (by
          field_simp [ne_of_gt hsqR]
          rw [hsq2, hsq14_2]
          ring),
        show y1 * y4 / (4 * sq) * (1 + sq14 / (4 * sq))⁻¹ = y1 * y4 * (4 * sq + sq14)⁻¹ by
          field_simp [show 4 * sq ≠ 0 by positivity, show 4 * sq + sq14 ≠ 0 by positivity]]
    ring
  have h2sq : (2 : ℝ) * 2 = 4 := by norm_num
  have hsq_delX : Real.sqrt (deltaX x1 4 4 x4 4 4) = y1 * y4 * sq :=
    sqrt_sq_mul (by positivity) (by unfold deltaX; ring)
  unfold gamma4fgcy vol4f volY volXf solY target_hSlice
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2sq, hsq_delX, lmfun_eq_zero_of_ge h1, lmfun_eq_lin_of_le h4', lmfun_one_eq,
      show dihY 2 y1 2 2 y4 2 = dihY 2 2 y1 2 2 y4 from dihY_eq_of_poly (by unfold deltaX; ring) (by
        unfold deltaX4; ring),
      show dihY 2 2 y4 2 2 y1 = dihY 2 2 y1 2 2 y4 from dihY_eq_of_poly (by unfold deltaX; ring) (by
        unfold deltaX4; ring),
      show dihY 2 y4 2 2 y1 2 = dihY 2 2 y1 2 2 y4 from dihY_eq_of_poly (by unfold deltaX; ring) (by
        unfold deltaX4; ring),
      hdih1, hdih4, hdih2, c1_iyou_eq, c2_iyou_eq]
  ring

private theorem slot_hL1 :
    ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ (2.80 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.05 : ℝ) →
      0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := fun y1 y4 h1 h1' h4 h4' => by
  have hy1lo := iys_y1_ge y1 h1
  rw [gamma4_slice_eq h1 (le_trans h1' iys_sqrt8_ge_280) h4 (by linarith
    [nb17_two_hminus_bounds.1])]
  refine checkIyouTree_sound .hSlice box_hL1 tree_hL1 cert_hL1 ![y1, 2, 2, y4, 2, 2] (box_mem_mk6 ?_
    ?_ ?_ ?_ ?_ ?_) <;>
    (simp only [box_hL1, vec6, qrToQ]; constructor <;> norm_num <;> linarith)

private theorem slot_hL23 :
    ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 → (2.05 : ℝ) ≤ y4 → y4 ≤ 2 * hminus →
      0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := fun y1 y4 h1 h1' h4 h4' => by
  have hy1lo := iys_y1_ge y1 h1; have hy1hi := le_trans h1' sqrt8_le_hi; have hy4hi := le_trans h4'
    two_hminus_le_hi
  rw [gamma4_slice_eq h1 h1' (by linarith) h4']
  refine checkIyouTree_sound .hSlice box_hL23 tree_hL23 cert_hL23 ![y1, 2, 2, y4, 2, 2] (box_mem_mk6
    ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (simp only [box_hL23, vec6, qrToQ]; constructor <;> norm_num <;> linarith)

/-! ## 3. Corner-Zone Derivative Slots (`hS1` and `hS4`) -/

private theorem slot_hS1 :
    ∀ t y4 : ℝ, (2.80 : ℝ) ≤ t → t ≤ Real.sqrt 8 → (2 : ℝ) ≤ y4 → y4 ≤ (2.05 : ℝ) →
      g4dDVolY1 t 2 2 y4 2 2 - g4dDVol4f1 t 2 2 y4 2 2 0 < 0 := fun y1 y4 h1 h1' h4 h4' => by
  have hy1hi := le_trans h1' sqrt8_le_hi
  have h1p : 2 * hplus ≤ y1 := by rw [iys_two_hplus]; linarith
  have h4m : y4 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hx1_le8 : y1 * y1 ≤ 8 := by have := mul_self_le_mul_self (by linarith) h1'; rwa
    [Real.mul_self_sqrt (by norm_num)] at this
  set x1 := y1 * y1; set x4 := y4 * y4; set sq := Real.sqrt (16 - x1 - x4)
  have hx4_le : x4 ≤ 2.05 * 2.05 := mul_self_le_of_le (by linarith) h4'
  have hsq_pos : 0 < 16 - x1 - x4 := by linarith
  have hm16x1 : 0 < 16 - x1 := by linarith
  have hsqR : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hden_pos : 0 < (16 - x1) * sq := mul_pos hm16x1 hsqR
  have hpos : 0 < target_hS1 ![y1, 2, 2, y4, 2, 2] := by
    refine checkIyouTree_sound .hS1 box_hS1 tree_hS1 cert_hS1 ![y1, 2, 2, y4, 2, 2] (box_mem_mk6 ?_
      ?_ ?_ ?_ ?_ ?_) <;>
      (simp only [box_hS1, vec6, qrToQ]; constructor <;> norm_num <;> linarith)
  have hident : (16 - x1) * sq * (g4dDVolY1 y1 2 2 y4 2 2 - g4dDVol4f1 y1 2 2 y4 2 2 0) =
      -target_hS1 ![y1, 2, 2, y4, 2, 2] := by
    have hsq_del : Real.sqrt (deltaY y1 2 2 y4 2 2) = y1 * y4 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaY deltaX; ring)
    have hsq_A1 : Real.sqrt (4 * x1 * deltaX x1 4 4 x4 4 4) = 2 * x1 * y4 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; ring)
    have hsq_A4 : Real.sqrt (4 * x4 * deltaX x4 4 4 x1 4 4) = 2 * x4 * y1 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; ring)
    have hsq_A2 : ∀ a b c d e f, deltaX a b c d e f = x1 * x4 * (16 - x1 - x4) →
        Real.sqrt (4 * 4 * deltaX a b c d e f) = 4 * y1 * y4 * sq := fun _ _ _ _ _ _ heq =>
      sqrt_sq_mul (by positivity) (by rw [heq]; ring)
    unfold g4dDVolY1 g4dDVol4f1 g4dDSolY1 g4dDSolY4 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS1
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [show y1 * y1 = x1 from rfl, show y4 * y4 = x4 from rfl, show (2 : ℝ) * 2 = 4 by
      norm_num,
        hsq_del, hsq_A1, hsq_A4,
        hsq_A2 4 4 x1 4 4 x4 (by unfold deltaX; ring),
        hsq_A2 4 x1 4 4 x4 4 (by unfold deltaX; ring),
        hsq_A2 4 4 x4 4 4 x1 (by unfold deltaX; ring),
        hsq_A2 4 x4 4 4 x1 4 (by unfold deltaX; ring),
        show upsX x1 4 4 = x1 * (16 - x1) by unfold upsX; ring,
        show upsX 4 4 x1 = x1 * (16 - x1) by unfold upsX; ring,
        show upsX 4 x1 4 = x1 * (16 - x1) by unfold upsX; ring,
        lmfun_eq_zero_of_ge h1p, lmfun_eq_lin_of_le h4m, lmfun_one_eq, c1_iyou_eq, c2_iyou_eq]
    unfold deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    have hx1_ne : x1 ≠ 0 := by dsimp [x1]; positivity
    have hx4_ne : x4 ≠ 0 := by dsimp [x4]; positivity
    have hx4lt : 16 - x4 ≠ 0 := by dsimp [x4]; nlinarith only [h4, h4']
    field_simp [show y1 ≠ 0 by linarith, show y4 ≠ 0 by linarith, hx1_ne, hx4_ne, ne_of_gt hsqR,
      ne_of_gt hm16x1, hx4lt, Real.pi_ne_zero]
    dsimp only [x1, x4]; ring
  nlinarith only [hident, hpos, hden_pos]

private theorem slot_hS4 :
    ∀ t : ℝ, (2 : ℝ) ≤ t → t ≤ (2.05 : ℝ) →
      0 < g4dDVolY4 (Real.sqrt 8) 2 2 t 2 2 - g4dDVol4f4 (Real.sqrt 8) 2 2 t 2 2 (-1 / (h0 - 1)) :=
        fun y4 h4 h4' => by
  set y1 := Real.sqrt 8; set x4 := y4 * y4; set sq := Real.sqrt (8 - x4)
  have hy1_pos : 0 < y1 := Real.sqrt_pos.mpr (by norm_num)
  have hx1_eq : y1 * y1 = 8 := Real.mul_self_sqrt (by norm_num)
  have h1p : 2 * hplus ≤ y1 := by rw [iys_two_hplus]; exact iys_sqrt8_ge
  have h4m : y4 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hx4_le : x4 ≤ 2.05 * 2.05 := mul_self_le_of_le (by linarith) h4'
  have hsq_pos : 0 < 8 - x4 := by linarith
  have hm16x4 : 0 < 16 - x4 := by linarith
  have hsqR : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hden_pos : 0 < (16 - x4) * sq := mul_pos hm16x4 hsqR
  have hdih4_lt2 : dihY y4 2 2 y1 2 2 < 2 := by
    have hA : Real.sqrt (4 * x4 * deltaX x4 4 4 8 4 4) = 2 * x4 * y1 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; linear_combination -4 * x4 ^ 2 * (8 - x4) *
        hx1_eq)
    have hApos : 0 < 2 * x4 * y1 * sq := by positivity
    unfold dihY dihXf
    have hdelta4 : deltaX4 x4 4 4 8 4 4 = -x4 * x4 := by unfold deltaX4; ring
    rw [show (2 : ℝ) * 2 = 4 by norm_num, hx1_eq, hA, hdelta4,
        atn2_eq_arctan_of_pos hApos]
    have hx4_ge : (4 : ℝ) ≤ x4 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h4)
    have hx4_le : x4 ≤ 4.21 := le_trans (mul_self_le_of_le (by linarith) h4') (by norm_num)
    have hsq_ge : (1.9 : ℝ) ≤ sq := by rw [Real.le_sqrt (by norm_num) hsq_pos.le]; linarith
    have hprod : (2.80 : ℝ) * 1.9 ≤ y1 * sq := mul_le_mul iys_sqrt8_ge_280 hsq_ge (by norm_num) (by
      linarith)
    have harg_le : -(-x4 * x4) / (2 * x4 * y1 * sq) ≤ 0.42 := by
      rw [div_le_iff₀ hApos]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 2 * x4))
        (by norm_num : (0 : ℝ) ≤ 0.42)
      nlinarith only [this, hx4_ge, hx4_le]
    have harg_nonneg : 0 ≤ -(-x4 * x4) / (2 * x4 * y1 * sq) := by
      rw [neg_mul, neg_neg]
      exact div_nonneg (by positivity) hApos.le
    have hatan := le_trans (arctan_le_self_of_nonneg harg_nonneg) harg_le
    linarith [Real.pi_lt_d6]
  have hpos : 0 < target_hS4 ![2, 2, 2, y4, 2, 2] := by
    refine checkIyouTree_sound .hS4 box_hS4 tree_hS4 cert_hS4 ![2, 2, 2, y4, 2, 2] (box_mem_mk6 ?_
      ?_ ?_ ?_ ?_ ?_) <;>
      (simp only [box_hS4, vec6, qrToQ]; constructor <;> norm_num <;> linarith)
  have hident : (16 - x4) * sq * (g4dDVolY4 y1 2 2 y4 2 2 - g4dDVol4f4 y1 2 2 y4 2 2 (-1 / (h0 -
    1))) =
      target_hS4 ![2, 2, 2, y4, 2, 2] + c2_iyou * (25 / 13 : ℝ) * ((16 - x4) * sq) * (2 - dihY y4 2
        2 y1 2 2) := by
    have hsq_del : Real.sqrt (deltaY y1 2 2 y4 2 2) = y1 * y4 * sq :=
      sqrt_sq_mul (by positivity) (by
        calc
          deltaY y1 2 2 y4 2 2 = 8 * x4 * (8 - x4) := by
            unfold deltaY deltaX
            rw [show (2 : ℝ) * 2 = 4 by norm_num, hx1_eq]
            dsimp [x4]
            ring
          _ = (y1 * y4) ^ 2 * (8 - x4) := by
            dsimp [x4]
            linear_combination -y4 ^ 2 * (8 - y4 * y4) * hx1_eq)
    have hsq_A1 : Real.sqrt (4 * 8 * deltaX 8 4 4 x4 4 4) = 2 * 8 * y4 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; dsimp [x4]; ring)
    have hsq_A4 : Real.sqrt (4 * x4 * deltaX x4 4 4 8 4 4) = 2 * x4 * y1 * sq :=
      sqrt_sq_mul (by positivity) (by unfold deltaX; linear_combination -4 * x4 ^ 2 * (8 - x4) *
        hx1_eq)
    have hsq_A2 : ∀ a b c d e f, deltaX a b c d e f = 8 * x4 * (8 - x4) →
        Real.sqrt (4 * 4 * deltaX a b c d e f) = 4 * y1 * y4 * sq := fun _ _ _ _ _ _ heq =>
      sqrt_sq_mul (by positivity) (by rw [heq]; dsimp [x4]; linear_combination -16 * (y4 * y4) * (8
        - y4 * y4) * hx1_eq)
    unfold g4dDVolY4 g4dDVol4f4 g4dDSolY1 g4dDSolY4 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS4
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [show y4 * y4 = x4 from rfl, show Real.sqrt 8 = y1 from rfl, show Real.sqrt (8 - x4) =
      sq from rfl,
        hx1_eq, show (2 : ℝ) * 2 = 4 by norm_num, hsq_del, hsq_A1, hsq_A4,
        hsq_A2 4 4 8 4 4 x4 (by unfold deltaX; ring), hsq_A2 4 8 4 4 x4 4 (by unfold deltaX; ring),
        hsq_A2 4 4 x4 4 4 8 (by unfold deltaX; ring), hsq_A2 4 x4 4 4 8 4 (by unfold deltaX; ring),
        show upsX x4 4 4 = x4 * (16 - x4) by unfold upsX; ring,
        show upsX 4 4 x4 = x4 * (16 - x4) by unfold upsX; ring,
        show upsX 4 x4 4 = x4 * (16 - x4) by unfold upsX; ring,
        lmfun_eq_zero_of_ge h1p, lmfun_eq_lin_of_le h4m, lmfun_one_eq,
        show (-1 / (h0 - 1)) / 2 = -(25 / 13 : ℝ) by norm_num [show h0 = (1.26 : ℝ) from rfl],
        c1_iyou_eq, c2_iyou_eq]
    unfold deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    field_simp [ne_of_gt hy1_pos, show y4 ≠ 0 by linarith, show x4 ≠ 0 by dsimp [x4]; positivity,
      ne_of_gt hsqR, ne_of_gt hm16x4, Real.pi_ne_zero]
    have hy1_2 : y1 ^ 2 = 8 := by linarith [hx1_eq]
    dsimp only [x4]; ring_nf; simp only [hy1_2]; ring
  have hslack : 0 < c2_iyou * (25 / 13 : ℝ) * ((16 - x4) * sq) * (2 - dihY y4 2 2 y1 2 2) :=
    mul_pos (mul_pos (mul_pos c2_iyou_pos (by norm_num)) hden_pos) (by linarith)
  nlinarith only [hident, hpos, hslack, hden_pos]

private theorem upsX_acb (a b c : ℝ) : upsX a c b = upsX a b c := by unfold upsX; ring
private theorem upsX_bac (a b c : ℝ) : upsX b a c = upsX a b c := by unfold upsX; ring
private theorem upsX_bca (a b c : ℝ) : upsX b c a = upsX a b c := by unfold upsX; ring
private theorem upsX_cab (a b c : ℝ) : upsX c a b = upsX a b c := by unfold upsX; ring
private theorem upsX_cba (a b c : ℝ) : upsX c b a = upsX a b c := by unfold upsX; ring
private theorem deltaX_p_3 (a b c d e f : ℝ) : deltaX c a b f d e = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_2 (a b c d e f : ℝ) : deltaX b c a e f d = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_4 (a b c d e f : ℝ) : deltaX d e c a b f = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_4' (a b c d e f : ℝ) : deltaX d b f a e c = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_5 (a b c d e f : ℝ) : deltaX e a f b d c = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_5' (a b c d e f : ℝ) : deltaX e c d b f a = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_6 (a b c d e f : ℝ) : deltaX f a e c d b = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_6' (a b c d e f : ℝ) : deltaX f d b c a e = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_1' (a b c d e f : ℝ) : deltaX a e f d b c = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_2' (a b c d e f : ℝ) : deltaX b f d e c a = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_3' (a b c d e f : ℝ) : deltaX c d e f a b = deltaX a b c d e f := by
  unfold deltaX
  ring
private theorem deltaX_p_4'' (a b c d e f : ℝ) : deltaX d c e a f b = deltaX a b c d e f := by
  unfold deltaX; ring
private theorem deltaX_p_5'' (a b c d e f : ℝ) : deltaX e f a b c d = deltaX a b c d e f := by
  unfold deltaX; ring
private theorem deltaX_p_6'' (a b c d e f : ℝ) : deltaX f b d c e a = deltaX a b c d e f := by
  unfold deltaX; ring

/-! ## 4. 6D Narrow-Axis Monotonicity (`hS2` via 4 Leaves; `hS3/hS5/hS6` via 0-Leaf V4 Symmetry) -/

private theorem slot_hS2 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := fun y1 y2 y3
        y4 y5 y6 hb => by
  have hd_pos : 0 < deltaY y1 y2 y3 y4 y5 y6 := iys_deltaY_pos hb
  rcases hb with ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
  have hy1lo := iys_y1_ge y1 h1; have hy1hi := le_trans h1' sqrt8_le_hi; have hy4hi := le_trans h4'
    two_hminus_le_hi
  have h2m : y2 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have h3m : y3 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have h5m : y5 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have h6m : y6 ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set delX := deltaX x1 x2 x3 x4 x5 x6; set sqD := Real.sqrt delX
  have hdel_pos : 0 < delX := hd_pos
  have hsqD_pos : 0 < sqD := Real.sqrt_pos.mpr hdel_pos
  have hx1h : x1 ≤ 8 := by have := mul_self_le_mul_self (by linarith) h1'; rwa [Real.mul_self_sqrt
    (by norm_num)] at this
  have hx1l : (7 : ℝ) ≤ x1 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy1lo)
  have hx2l : (4 : ℝ) ≤ x2 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h2)
  have hx2h : x2 ≤ 4.01 := le_trans (mul_self_le_of_le (by linarith) h2') (by norm_num)
  have hx3l : (4 : ℝ) ≤ x3 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h3)
  have hx3h : x3 ≤ 4.01 := le_trans (mul_self_le_of_le (by linarith) h3') (by norm_num)
  have hx4l : (4 : ℝ) ≤ x4 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h4)
  have hx4h : x4 ≤ 6.08 := le_trans (mul_self_le_of_le (by linarith) hy4hi) (by norm_num)
  have hx5l : (4 : ℝ) ≤ x5 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h5)
  have hx5h : x5 ≤ 4.01 := le_trans (mul_self_le_of_le (by linarith) h5') (by norm_num)
  have hx6l : (4 : ℝ) ≤ x6 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) h6)
  have hx6h : x6 ≤ 4.01 := le_trans (mul_self_le_of_le (by linarith) h6') (by norm_num)
  have hdih2_lt_pi2 : dihY y2 y3 y1 y5 y6 y4 < Real.pi / 2 := by
    unfold dihY dihXf
    have hd_eq : deltaX x2 x3 x1 x5 x6 x4 = delX := deltaX_p_2 x1 x2 x3 x4 x5 x6
    have hApos : 0 < Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4) := by
      rw [hd_eq]
      exact Real.sqrt_pos.mpr (by positivity)
    rw [atn2_eq_arctan_of_pos hApos]
    have hd4_pos : 0 < deltaX4 x2 x3 x1 x5 x6 x4 := by
      unfold deltaX4
      nlinarith only [hx1l, hx1h, hx2l, hx2h, hx3l, hx3h, hx4l, hx4h, hx5l, hx5h, hx6l, hx6h]
    have hatan : Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 x4) / Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5
      x6 x4)) < 0 := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_neg_of_neg_of_pos (by linarith)
        hApos)
    linarith
  have hpos : 0 < target_hS2 ![y1, y2, y3, y4, y5, y6] := by
    refine checkIyouTree_sound .hS2 box_hS2 tree_hS2 cert_hS2 ![y1, y2, y3, y4, y5, y6] (box_mem_mk6
      ?_ ?_ ?_ ?_ ?_ ?_) <;>
      (simp only [box_hS2, vec6, qrToQ]; constructor <;> norm_num <;> linarith)
  have hident : sqD * (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) =
      target_hS2 ![y1, y2, y3, y4, y5, y6] + c2_iyou * (25 / 13 : ℝ) * (Real.pi / 2 - dihY y2 y3 y1
        y5 y6 y4) * sqD := by
    have hA1_del : Real.sqrt (4 * x1 * delX) = 2 * y1 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x1]; ring)
    have hA2_del : Real.sqrt (4 * x2 * delX) = 2 * y2 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x2]; ring)
    have hA3_del : Real.sqrt (4 * x3 * delX) = 2 * y3 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x3]; ring)
    have hA4_del : Real.sqrt (4 * x4 * delX) = 2 * y4 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x4]; ring)
    have hA5_del : Real.sqrt (4 * x5 * delX) = 2 * y5 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x5]; ring)
    have hA6_del : Real.sqrt (4 * x6 * delX) = 2 * y6 * sqD :=
      sqrt_sq_mul (by linarith) (by dsimp [x6]; ring)
    have hu126 : upsX x1 x2 x6 ≠ 0 := ne_of_gt (by unfold upsX; nlinarith only [hx1l, hx1h, hx2l,
      hx2h, hx6l, hx6h])
    have hu234 : upsX x2 x3 x4 ≠ 0 := ne_of_gt (by unfold upsX; nlinarith only [hx2l, hx2h, hx3l,
      hx3h, hx4l, hx4h])
    unfold g4dDVolY2 g4dDVol4f2 g4dDSolY2 g4dDSolY5 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS2
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [deltaX_p_1' x1 x2 x3 x4 x5 x6, deltaX_p_3 x1 x2 x3 x4 x5 x6, deltaX_p_3' x1 x2 x3 x4 x5 x6,
        deltaX_p_4'' x1 x2 x3 x4 x5 x6, deltaX_p_4' x1 x2 x3 x4 x5 x6, deltaX_p_4 x1 x2 x3 x4 x5 x6,
        deltaX_p_5 x1 x2 x3 x4 x5 x6, deltaX_p_5'' x1 x2 x3 x4 x5 x6, deltaX_p_5' x1 x2 x3 x4 x5 x6,
        deltaX_p_6 x1 x2 x3 x4 x5 x6, deltaX_p_6' x1 x2 x3 x4 x5 x6,
        deltaX_p_2 x1 x2 x3 x4 x5 x6, deltaX_p_2' x1 x2 x3 x4 x5 x6]
    rw [show deltaY y1 y2 y3 y4 y5 y6 = delX from rfl,
        show y1 * y1 = x1 from rfl, show y2 * y2 = x2 from rfl, show y3 * y3 = x3 from rfl,
        show y4 * y4 = x4 from rfl, show y5 * y5 = x5 from rfl, show y6 * y6 = x6 from rfl]
    rw [show deltaX x1 x2 x3 x4 x5 x6 = delX from rfl,
        hA1_del, hA2_del, hA3_del, hA4_del, hA5_del, hA6_del, show Real.sqrt delX = sqD from rfl]
    rw [upsX_acb x1 x2 x6, upsX_bac x1 x2 x6, upsX_bca x1 x2 x6, upsX_cab x1 x2 x6, upsX_cba x1 x2
      x6,
        upsX_acb x2 x3 x4, upsX_bac x2 x3 x4, upsX_bca x2 x3 x4, upsX_cab x2 x3 x4, upsX_cba x2 x3
          x4]
    simp only [
        show g4dDX2 x1 x2 x3 x4 x5 x6 = dX1_iyou x2 x1 x3 x5 x4 x6 by unfold g4dDX2 dX1_iyou; ring,
        show g4dDX3 x1 x2 x3 x4 x5 x6 = dX1_iyou x3 x1 x2 x6 x4 x5 by unfold g4dDX3 dX1_iyou; ring,
        show g4dDX6 x1 x5 x6 x4 x2 x3 = dX1_iyou x3 x1 x2 x6 x4 x5 by unfold g4dDX6 dX1_iyou; ring,
        show deltaX4 x2 x3 x1 x5 x6 x4 = dX4_iyou x2 x3 x1 x5 x6 x4 by
          unfold deltaX4 dX4_iyou
          ring,
        show g4dDX1 x2 x3 x1 x5 x6 x4 = dX1_iyou x2 x3 x1 x5 x6 x4 by unfold g4dDX1 dX1_iyou; ring,
        show deltaX4 x2 x6 x4 x5 x3 x1 = dX4_iyou x2 x3 x1 x5 x6 x4 by
          unfold deltaX4 dX4_iyou
          ring,
        show g4dDX1 x2 x6 x4 x5 x3 x1 = dX1_iyou x2 x3 x1 x5 x6 x4 by unfold g4dDX1 dX1_iyou; ring,
        show g4dDX2 x3 x1 x2 x6 x4 x5 = dX1_iyou x1 x3 x2 x4 x6 x5 by unfold g4dDX2 dX1_iyou; ring,
        show deltaX5 x3 x4 x5 x6 x1 x2 = dX1_iyou x1 x3 x2 x4 x6 x5 by
          unfold deltaX5 dX1_iyou
          ring,
        show deltaX5 x4 x3 x5 x1 x6 x2 = dX4_iyou x3 x4 x5 x6 x1 x2 by
          unfold deltaX5 dX4_iyou
          ring,
        show g4dDX6 x4 x5 x3 x1 x2 x6 = dX4_iyou x3 x4 x5 x6 x1 x2 by unfold g4dDX6 dX4_iyou; ring,
        show g4dDX3 x4 x2 x6 x1 x5 x3 = dX4_iyou x3 x4 x5 x6 x1 x2 by unfold g4dDX3 dX4_iyou; ring,
        show deltaX5 x6 x1 x5 x3 x4 x2 = dX4_iyou x1 x6 x5 x4 x3 x2 by
          unfold deltaX5 dX4_iyou
          ring,
        show g4dDX2 x6 x4 x2 x3 x1 x5 = dX4_iyou x1 x6 x5 x4 x3 x2 by unfold g4dDX2 dX4_iyou; ring,
        lmfun_eq_zero_of_ge h1, lmfun_eq_lin_of_le h2m, lmfun_eq_lin_of_le h3m,
        lmfun_eq_lin_of_le h4', lmfun_eq_lin_of_le h5m, lmfun_eq_lin_of_le h6m,
        show (-1 / (h0 - 1)) / 2 = -(25 / 13 : ℝ) by norm_num [show h0 = (1.26 : ℝ) from rfl],
        c1_iyou_eq, c2_iyou_eq]
    field_simp [show y1 ≠ 0 by linarith, show y2 ≠ 0 by linarith, show y3 ≠ 0 by linarith,
      show y4 ≠ 0 by linarith, show y5 ≠ 0 by linarith, show y6 ≠ 0 by linarith,
      ne_of_gt hsqD_pos, hu126, hu234, Real.pi_ne_zero]
    dsimp only [x1, x2, x3, x4, x5, x6]; ring
  have hslack : 0 < c2_iyou * (25 / 13 : ℝ) * (Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4) * sqD :=
    mul_pos (mul_pos (mul_pos c2_iyou_pos (by norm_num)) (by linarith)) hsqD_pos
  nlinarith only [hident, hpos, hslack, hsqD_pos]

/-! ### 0-Leaf Tetrahedral V4 Symmetries (`hS3`, `hS5`, `hS6` from `hS2`) -/

private theorem dihY_swap23_56 (a1 a2 a3 a4 a5 a6 : ℝ) :
    dihY a1 a3 a2 a4 a6 a5 = dihY a1 a2 a3 a4 a5 a6 :=
  dihY_eq_of_poly (by unfold deltaX; ring) (by unfold deltaX4; ring)

private theorem solY_swap23_56 (a1 a2 a3 a4 a5 a6 : ℝ) :
    solY a1 a3 a2 a4 a6 a5 = solY a1 a2 a3 a4 a5 a6 := by
  unfold solY; rw [dihY_swap23_56, dihY_swap23_56 a3, dihY_swap23_56 a2]; ring

private theorem gamma4fgcy_sym_23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y3 y2 y4 y6 y5 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  simp only [show deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by unfold deltaX; ring,
      solY_swap23_56 y1 y2 y3 y4 y5 y6, solY_swap23_56 y1 y5 y6 y4 y2 y3,
      solY_swap23_56 y4 y2 y6 y1 y5 y3, solY_swap23_56 y4 y5 y3 y1 y2 y6,
      dihY_swap23_56 y1 y2 y3 y4 y5 y6, dihY_swap23_56 y3 y1 y2 y6 y4 y5, dihY_swap23_56 y2 y3 y1 y5
        y6 y4,
      dihY_eq_of_poly (by unfold deltaX; ring) (by unfold deltaX4; ring) (a1 := y4) (a2 := y2) (a3
        := y6) (a4 := y1) (a5 := y5) (a6 := y3) (b1 := y4) (b2 := y3) (b3 := y5) (b4 := y1) (b5 :=
        y6) (b6 := y2)]
  ring

private theorem gamma4fgcy_sym_25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y5 y6 y4 y2 y3 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  rw [show deltaX (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) =
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by unfold deltaX; ring,
      dihY_eq_of_poly (by unfold deltaX; ring) (by unfold deltaX4; ring) (a1 := y1) (a2 := y5) (a3
        := y6) (a4 := y4) (a5 := y2) (a6 := y3) (b1 := y1) (b2 := y2) (b3 := y3) (b4 := y4) (b5 :=
        y5) (b6 := y6),
      ← dihY_swap23_56 y5 y1 y6 y2 y4 y3,
      dihY_eq_of_poly (by unfold deltaX; ring) (by unfold deltaX4; ring) (a1 := y4) (a2 := y6) (a3
        := y2) (a4 := y1) (a5 := y3) (a6 := y5) (b1 := y4) (b2 := y3) (b3 := y5) (b4 := y1) (b5 :=
        y6) (b6 := y2),
      ← dihY_swap23_56 y2 y3 y1 y5 y6 y4]
  ring

private theorem slot_hS_transport {a1 a2 a3 a4 a5 a6 d : ℝ} {f : ℝ → ℝ}
    (hb' : iysInBox a1 a2 a3 a4 a5 a6)
    (h1 : HasDerivAt f d a2)
    (hfun : f = fun t => gamma4fgcy a1 t a3 a4 a5 a6 lmfun) : 0 < d := by
  have h2 := gamma4fgcy_hasDerivAt_y2 a1 a2 a3 a4 a5 a6 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge a1 hb'.1]) (by linarith [hb'.2.2.1]) (by linarith [hb'.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.1]) (by linarith [hb'.2.2.2.2.2.2.2.2.1]) (by linarith
      [hb'.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb') (iys_lmfun_affine_deriv (by linarith [hb'.2.2.2.1]))
  rw [hfun] at h1; rw [h1.unique h2]; exact slot_hS2 a1 a2 a3 a4 a5 a6 hb'

private theorem slot_hS3 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY3 y1 y2 y3 y4 y5 y6 - g4dDVol4f3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := fun y1 y2 y3
        y4 y5 y6 hb =>
  slot_hS_transport ⟨hb.1, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.1, hb.2.2.2.1,
    hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.2.2.1⟩
    (gamma4fgcy_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) (by linarith [iys_y1_ge y1 hb.1])
      (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
      (by linarith [hb.2.2.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1]) (iys_deltaY_pos
        hb)
      (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.1])))
    (funext fun t => (gamma4fgcy_sym_23 y1 y2 t y4 y5 y6 lmfun).symm)

private theorem slot_hS5 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY5 y1 y2 y3 y4 y5 y6 - g4dDVol4f5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := fun y1 y2 y3
        y4 y5 y6 hb =>
  slot_hS_transport ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
    (gamma4fgcy_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) (by linarith [iys_y1_ge y1 hb.1])
      (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
      (by linarith [hb.2.2.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1]) (iys_deltaY_pos
        hb)
      (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.2.2.2.2.1])))
    (funext fun t => (gamma4fgcy_sym_25 y1 y2 y3 y4 t y6 lmfun).symm)

private theorem slot_hS6 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY6 y1 y2 y3 y4 y5 y6 - g4dDVol4f6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := fun y1 y2 y3
        y4 y5 y6 hb =>
  slot_hS_transport ⟨hb.1, hb.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.1, hb.2.2.2.1⟩
    (gamma4fgcy_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) (by linarith [iys_y1_ge y1 hb.1])
      (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.1])
      (by linarith [hb.2.2.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1]) (iys_deltaY_pos
        hb)
      (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.2.2.2.2.2.2])))
    (funext fun t => by rw [← gamma4fgcy_sym_25 y1 y2 y3 y4 y5 t lmfun, ← gamma4fgcy_sym_23 y1 y5 t
      y4 y2 y3 lmfun])

/-! ## 5. Final Bank Closure (`nliTskIYOUOBFsharpv2`) -/

/-- Full zero-legacy `AnalyticBase56` proof of `bank_TSKAJXYIYOUOBFsharpv2`. -/
theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 :=
  bank_TSKAJXYIYOUOBFsharpv2_of_slots slot_hS2 slot_hS3 slot_hS5 slot_hS6
    slot_hS1 slot_hS4 slot_hL1 slot_hL23

end Kepler.Nli.Backport3.IyouSharpV2Close
