/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.Backport3.Backport3PolyCore
public import LeanPool.Kepler.Nli.Certs.Tier1Diet.BernPolyHelpersSound
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17

/-!
# Backport3Poly Close

Kepler.Nli.Backport3.Backport3PolyClose — Exact-type BernPoly replacements for:
1. `LP_5735387903` (`lpIneqStatement_090` + `CertifiedIneqHolds "5735387903"`):
   1-leaf 6D BernPoly replacing 17 files / 16.44 MiB / 4,377 LOC (`C5735387903`).
2. `NliBanks2` (`bank_BIXPCGW6652007036a2`, `bank_BIXPCGW1738910218a2`,
   `bank_BIXPCGW7080972881a2`, `bank_TSKAJXYTADIAMB`):
   7 BernPoly leaves replacing 11.99 MiB / 1,165 LOC.
3. Three W0 `deltaY > 0` lemmas (`deltaY_pos_of_252`, `deltaY_pos_of_301`, `deltaY_pos_of_s8`)
   replacing `Kepler.Nli.Slim.DeltaXCorners`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section


namespace Kepler.Nli.Backport3.Backport3PolyClose

open Kepler.Text
open Kepler.Assembly
open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.T11Direct.BernBoxSound
open Kepler.Nli.Tier1Diet.BernPolyHelpersCore
open Kepler.Nli.Tier1Diet.BernPolyHelpersSound
open Kepler.Nli.Backport3.Backport3PolyCore

/-! ## 1. Polynomial evaluation and half-angle `arctan` bridges -/

private theorem c_evalPoly_pRhoX {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pRhoX x1 x2 x3 x4 x5 x6) t =
      rhoX (evalPoly x1 t) (evalPoly x2 t) (evalPoly x3 t)
        (evalPoly x4 t) (evalPoly x5 t) (evalPoly x6 t) := by
  unfold pRhoX rhoX
  simp only [c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq]
  norm_num; ring

private theorem sq_bounds_of {a b c d y : ℝ} (ha : 0 ≤ a) (hl : a ≤ y) (hh : y ≤ b)
    (hc : c ≤ a * a) (hd : b * b ≤ d) : c ≤ y * y ∧ y * y ≤ d :=
  let hy := le_trans ha hl
  ⟨le_trans hc (mul_le_mul hl hl ha hy), le_trans (mul_le_mul hh hh hy (le_trans hy hh)) hd⟩

private theorem sq_bounds_252 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ 3969 / 625 :=
  sq_bounds_of (by norm_num) hy.1 hy.2 (by norm_num) (by norm_num)

private theorem sq_bounds_2s8 {y : ℝ} (hl : 2 ≤ y) (hh : y ≤ Real.sqrt 8) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ 8 :=
  sq_bounds_of (by norm_num) hl hh (by norm_num) (by rw [Real.mul_self_sqrt (by norm_num)])

private theorem sq_bounds_hmp {y1 : ℝ} (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus) :
    (6068 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 7027 / 1000 := by
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  exact sq_bounds_of (by norm_num) (by linarith : (2.4635 : ℝ) ≤ y1) (by linarith : y1 ≤ 2.6508)
    (by norm_num) (by norm_num)

private theorem unit_box_mem {s lo diff z : ℝ} (hd : 0 < diff)
    (h1 : lo ≤ s * z) (h2 : s * z ≤ lo + diff) :
    0 ≤ (s * z - lo) / diff ∧ (s * z - lo) / diff ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.mpr h1) hd.le, (div_le_one hd).mpr (by linarith)⟩

private theorem unit_fin6_mem {v0 v1 v2 v3 v4 v5 : ℝ}
    (h0 : 0 ≤ v0 ∧ v0 ≤ 1) (h1 : 0 ≤ v1 ∧ v1 ≤ 1) (h2 : 0 ≤ v2 ∧ v2 ≤ 1)
    (h3 : 0 ≤ v3 ∧ v3 ≤ 1) (h4 : 0 ≤ v4 ∧ v4 ≤ 1) (h5 : 0 ≤ v5 ∧ v5 ≤ 1) :
    ∀ i : Fin 6, 0 ≤ ![v0, v1, v2, v3, v4, v5] i ∧ ![v0, v1, v2, v3, v4, v5] i ≤ 1
  | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5

private theorem lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_contra hle
  push Not at hle
  exact absurd h (not_lt.mpr (mul_le_mul hle hle hb (le_trans hb hle)))

private theorem arctan_half_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.arctan (2 * r / (1 - r * r)) = 2 * Real.arctan r := by
  have hrr : r * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hr0 hr1.le) hr1
  have hadd := Real.arctan_add hrr
  have heq : (r + r) / (1 - r * r) = 2 * r / (1 - r * r) := by ring
  rw [heq] at hadd
  linarith

private theorem dihY_gt_of_tan2_half {y1 y2 y3 y4 y5 y6 c r θ : ℝ}
    (hy1 : 0 < y1) (hc : 0 < c)
    (htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      c * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcq : c ≤ (2 * r / (1 - r * r)) * (2 * r / (1 - r * r)))
    (hθ : θ ≤ Real.pi / 2 - 2 * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11 + r
      ^ 13 / 13)) :
    θ < dihY y1 y2 y3 y4 y5 y6 := by
  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := by
    have hnn : 0 ≤ delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := mul_self_nonneg _
    have hch : 0 < c * (4 * (y1 * y1)) := by positivity
    rw [← mul_assoc] at htan
    exact (mul_pos_iff_of_pos_left hch).mp (lt_of_le_of_lt hnn htan)
  rw [dihY_eq_pi_div_two_sub_arctan hy1 hd]
  set s := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (by
    positivity)
  set q := 2 * r / (1 - r * r)
  have hrr : r * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hr0 hr1.le) hr1
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (sub_nonneg.mpr hrr.le)
  have hlt : delta4Y y1 y2 y3 y4 y5 y6 < q * s := by
    have h1 : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 < (q * s) * (q * s) := by
      have : (q * s) * (q * s) = (q * q) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
        rw [← hs_sq]; ring
      rw [this]
      exact lt_of_lt_of_le htan (mul_le_mul_of_nonneg_right hcq (by positivity))
    exact lt_of_sq_lt (mul_nonneg hq0 hs_pos.le) h1
  have hdiv : delta4Y y1 y2 y3 y4 y5 y6 / s < q := (div_lt_iff₀ hs_pos).mpr hlt
  have ha1 := Real.arctan_strictMono hdiv
  have ha2 : Real.arctan q = 2 * Real.arctan r := arctan_half_angle hr0 hr1
  have ha3 := arctan_le_poly13 hr0
  linarith

private theorem dihY_lt_of_d4_pos_or_tan2_half {y1 y2 y3 y4 y5 y6 c r θ : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        c * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcq : c ≤ (2 * r / (1 - r * r)) * (2 * r / (1 - r * r)))
    (hpi : Real.pi / 2 < θ)
    (hθ : Real.pi / 2 + 2 * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11 + r ^
      13 / 13) ≤ θ) :
    dihY y1 y2 y3 y4 y5 y6 < θ := by
  rw [dihY_eq_pi_div_two_sub_arctan hy1 hd]
  set s := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (by
    positivity)
  rcases hdisj with hd4 | htan
  · have hpos : 0 < Real.arctan (delta4Y y1 y2 y3 y4 y5 y6 / s) :=
      Real.arctan_pos.mpr (div_pos hd4 hs_pos)
    linarith
  · set q := 2 * r / (1 - r * r)
    have hrr : r * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hr0 hr1.le) hr1
    have hq0 : 0 ≤ q := div_nonneg (by linarith) (sub_nonneg.mpr hrr.le)
    have hlt : -(delta4Y y1 y2 y3 y4 y5 y6) < q * s := by
      have h1 : (-(delta4Y y1 y2 y3 y4 y5 y6)) * (-(delta4Y y1 y2 y3 y4 y5 y6)) < (q * s) * (q * s)
        := by
        have : (q * s) * (q * s) = (q * q) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
          rw [← hs_sq]; ring
        rw [this, neg_mul_neg]
        exact lt_of_lt_of_le htan (mul_le_mul_of_nonneg_right hcq (by positivity))
      exact lt_of_sq_lt (mul_nonneg hq0 hs_pos.le) h1
    have hdiv : -(delta4Y y1 y2 y3 y4 y5 y6) / s < q := (div_lt_iff₀ hs_pos).mpr hlt
    have ha1 := Real.arctan_strictMono hdiv
    have hneg : -(delta4Y y1 y2 y3 y4 y5 y6) / s = -(delta4Y y1 y2 y3 y4 y5 y6 / s) := by ring
    rw [hneg, Real.arctan_neg] at ha1
    have ha2 : Real.arctan q = 2 * Real.arctan r := arctan_half_angle hr0 hr1
    have ha3 := arctan_le_poly13 hr0
    linarith

/-! ## 2. W0 `deltaY > 0` lemmas (pure-Int 64-corner concavity; retires BernPoly delta certs) -/

private def deltaXInt (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
  x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
  x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
  x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private def pickI (b : Bool) (lo hi : Int) : Int := if b then hi else lo

private def deltaXCornersPosB (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Int) : Bool :=
  [false, true].all fun c1 =>
  [false, true].all fun c2 =>
  [false, true].all fun c3 =>
  [false, true].all fun c4 =>
  [false, true].all fun c5 =>
  [false, true].all fun c6 =>
    decide (0 < deltaXInt (pickI c1 a1 b1) (pickI c2 a2 b2) (pickI c3 a3 b3)
      (pickI c4 a4 b4) (pickI c5 a5 b5) (pickI c6 a6 b6))

private theorem deltaXInt_cast (x1 x2 x3 x4 x5 x6 : Int) :
    (deltaXInt x1 x2 x3 x4 x5 x6 : ℝ) =
      deltaX (x1 : ℝ) (x2 : ℝ) (x3 : ℝ) (x4 : ℝ) (x5 : ℝ) (x6 : ℝ) := by
  unfold deltaXInt deltaX; push_cast; ring

private theorem quad_concave_pos {a b c p q x : ℝ} (hc : c ≤ 0) (ha : a ≤ x) (hb : x ≤ b)
    (h0 : 0 < c * a * a + p * a + q) (h1 : 0 < c * b * b + p * b + q) :
    0 < c * x * x + p * x + q := by
  by_cases hab : a = b
  · subst hab; rw [le_antisymm hb ha]; exact h0
  · have hd : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans ha hb) hab)
    have hid : (b - a) * (c * x * x + p * x + q) =
        (b - x) * (c * a * a + p * a + q) + (x - a) * (c * b * b + p * b + q) +
        (-c) * (b - a) * (b - x) * (x - a) := by ring
    have hnn : 0 ≤ (-c) * (b - a) * (b - x) * (x - a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc) hd.le) (sub_nonneg.mpr hb))
        (sub_nonneg.mpr ha)
    have hpos : 0 < (b - x) * (c * a * a + p * a + q) + (x - a) * (c * b * b + p * b + q) := by
      by_cases hxa : x = a
      · subst hxa; rw [sub_self, zero_mul, add_zero]; exact mul_pos hd h0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) h0.le)
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm hxa))) h1)
    exact (mul_pos_iff_of_pos_left hd).mp (by linarith)

private theorem deltaX_concave_1 {a b x1 x2 x3 x4 x5 x6 : ℝ}
    (hx4 : 0 ≤ x4) (ha : a ≤ x1) (hb : x1 ≤ b)
    (h0 : 0 < deltaX a x2 x3 x4 x5 x6) (h1 : 0 < deltaX b x2 x3 x4 x5 x6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  let p := x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6
  let q := x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 -
    x4 * x5 * x6
  have hf : ∀ u : ℝ, deltaX u x2 x3 x4 x5 x6 = (-x4) * u * u + p * u + q := fun u => by
    dsimp only [p, q]; unfold deltaX; ring
  rw [hf] at h0 h1 ⊢
  exact quad_concave_pos (by linarith) ha hb h0 h1

private theorem deltaX_pos_of_corners_int (s a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Int)
    (hs : 0 < s) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0
      ≤ a6)
    (hck : deltaXCornersPosB a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : (a1 : ℝ) ≤ (s : ℝ) * x1 ∧ (s : ℝ) * x1 ≤ (b1 : ℝ))
    (h2 : (a2 : ℝ) ≤ (s : ℝ) * x2 ∧ (s : ℝ) * x2 ≤ (b2 : ℝ))
    (h3 : (a3 : ℝ) ≤ (s : ℝ) * x3 ∧ (s : ℝ) * x3 ≤ (b3 : ℝ))
    (h4 : (a4 : ℝ) ≤ (s : ℝ) * x4 ∧ (s : ℝ) * x4 ≤ (b4 : ℝ))
    (h5 : (a5 : ℝ) ≤ (s : ℝ) * x5 ∧ (s : ℝ) * x5 ≤ (b5 : ℝ))
    (h6 : (a6 : ℝ) ≤ (s : ℝ) * x6 ∧ (s : ℝ) * x6 ≤ (b6 : ℝ)) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hc : ∀ (c1 c2 c3 c4 c5 c6 : Bool),
      0 < deltaX (pickI c1 a1 b1 : ℝ) (pickI c2 a2 b2 : ℝ) (pickI c3 a3 b3 : ℝ)
        (pickI c4 a4 b4 : ℝ) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ) := by
    intro c1 c2 c3 c4 c5 c6
    have hall := hck
    unfold deltaXCornersPosB at hall
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at
      hall
    have hi : 0 < deltaXInt (pickI c1 a1 b1) (pickI c2 a2 b2) (pickI c3 a3 b3)
        (pickI c4 a4 b4) (pickI c5 a5 b5) (pickI c6 a6 b6) :=
      hall c1 (by cases c1 <;> simp) c2 (by cases c2 <;> simp) c3 (by cases c3 <;> simp)
        c4 (by cases c4 <;> simp) c5 (by cases c5 <;> simp) c6 (by cases c6 <;> simp)
    rw [← deltaXInt_cast]
    exact_mod_cast hi
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have ha1' : (0 : ℝ) ≤ a1 := by exact_mod_cast ha1
  have ha2' : (0 : ℝ) ≤ a2 := by exact_mod_cast ha2
  have ha3' : (0 : ℝ) ≤ a3 := by exact_mod_cast ha3
  have ha4' : (0 : ℝ) ≤ a4 := by exact_mod_cast ha4
  have ha5' : (0 : ℝ) ≤ a5 := by exact_mod_cast ha5
  have ha6' : (0 : ℝ) ≤ a6 := by exact_mod_cast ha6
  have hx1_nn : 0 ≤ (s : ℝ) * x1 := le_trans ha1' h1.1
  have hx2_nn : 0 ≤ (s : ℝ) * x2 := le_trans ha2' h2.1
  have hx3_nn : 0 ≤ (s : ℝ) * x3 := le_trans ha3' h3.1
  have hx4_nn : 0 ≤ (s : ℝ) * x4 := le_trans ha4' h4.1
  have hx5_nn : 0 ≤ (s : ℝ) * x5 := le_trans ha5' h5.1
  have hx6_nn : 0 ≤ (s : ℝ) * x6 := le_trans ha6' h6.1
  have hpick_nn : ∀ {a b : Int} (c : Bool), (0 : ℝ) ≤ a → (a : ℝ) ≤ b → 0 ≤ (pickI c a b : ℝ) := by
    intro a b c ha hab; cases c <;> simp only [pickI, Bool.false_eq_true, ↓reduceIte]
    · exact ha
    · exact le_trans ha hab
  have hb1 : (a1 : ℝ) ≤ b1 := le_trans h1.1 h1.2
  have hb2 : (a2 : ℝ) ≤ b2 := le_trans h2.1 h2.2
  have hb3 : (a3 : ℝ) ≤ b3 := le_trans h3.1 h3.2
  have hb4 : (a4 : ℝ) ≤ b4 := le_trans h4.1 h4.2
  have hb5 : (a5 : ℝ) ≤ b5 := le_trans h5.1 h5.2
  have hb6 : (a6 : ℝ) ≤ b6 := le_trans h6.1 h6.2
  have step1 : ∀ c2 c3 c4 c5 c6,
      0 < deltaX ((s : ℝ) * x1) (pickI c2 a2 b2 : ℝ) (pickI c3 a3 b3 : ℝ)
        (pickI c4 a4 b4 : ℝ) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ) := fun c2 c3 c4 c5 c6 =>
    deltaX_concave_1 (hpick_nn c4 ha4' hb4) h1.1 h1.2 (by simpa [pickI] using hc false c2 c3 c4 c5
      c6)
      (by simpa [pickI] using hc true c2 c3 c4 c5 c6)
  have step2 : ∀ c3 c4 c5 c6,
      0 < deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) (pickI c3 a3 b3 : ℝ)
        (pickI c4 a4 b4 : ℝ) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ) := fun c3 c4 c5 c6 => by
    have hrot : ∀ u, deltaX ((s : ℝ) * x1) u (pickI c3 a3 b3 : ℝ) (pickI c4 a4 b4 : ℝ) (pickI c5 a5
      b5 : ℝ) (pickI c6 a6 b6 : ℝ) =
        deltaX u (pickI c3 a3 b3 : ℝ) ((s : ℝ) * x1) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ)
          (pickI c4 a4 b4 : ℝ) := by
      intro u; unfold deltaX; ring
    rw [hrot]
    exact deltaX_concave_1 (hpick_nn c5 ha5' hb5) h2.1 h2.2
      (by rw [← hrot]; simpa [pickI] using step1 false c3 c4 c5 c6)
      (by rw [← hrot]; simpa [pickI] using step1 true c3 c4 c5 c6)
  have step3 : ∀ c4 c5 c6,
      0 < deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3)
        (pickI c4 a4 b4 : ℝ) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ) := fun c4 c5 c6 => by
    have hrot : ∀ u, deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) u (pickI c4 a4 b4 : ℝ) (pickI c5 a5 b5 :
      ℝ) (pickI c6 a6 b6 : ℝ) =
        deltaX u ((s : ℝ) * x1) ((s : ℝ) * x2) (pickI c6 a6 b6 : ℝ) (pickI c4 a4 b4 : ℝ) (pickI c5
          a5 b5 : ℝ) := by
      intro u; unfold deltaX; ring
    rw [hrot]
    exact deltaX_concave_1 (hpick_nn c6 ha6' hb6) h3.1 h3.2
      (by rw [← hrot]; simpa [pickI] using step2 false c4 c5 c6)
      (by rw [← hrot]; simpa [pickI] using step2 true c4 c5 c6)
  have step4 : ∀ c5 c6,
      0 < deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3)
        ((s : ℝ) * x4) (pickI c5 a5 b5 : ℝ) (pickI c6 a6 b6 : ℝ) := fun c5 c6 => by
    have hrot : ∀ u, deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3) u (pickI c5 a5 b5 : ℝ)
      (pickI c6 a6 b6 : ℝ) =
        deltaX u ((s : ℝ) * x2) (pickI c6 a6 b6 : ℝ) ((s : ℝ) * x1) (pickI c5 a5 b5 : ℝ) ((s : ℝ) *
          x3) := by
      intro u; unfold deltaX; ring
    rw [hrot]
    exact deltaX_concave_1 hx1_nn h4.1 h4.2
      (by rw [← hrot]; simpa [pickI] using step3 false c5 c6)
      (by rw [← hrot]; simpa [pickI] using step3 true c5 c6)
  have step5 : ∀ c6,
      0 < deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3)
        ((s : ℝ) * x4) ((s : ℝ) * x5) (pickI c6 a6 b6 : ℝ) := fun c6 => by
    have hrot : ∀ u, deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3) ((s : ℝ) * x4) u (pickI c6
      a6 b6 : ℝ) =
        deltaX u ((s : ℝ) * x1) (pickI c6 a6 b6 : ℝ) ((s : ℝ) * x2) ((s : ℝ) * x4) ((s : ℝ) * x3) :=
          by
      intro u; unfold deltaX; ring
    rw [hrot]
    exact deltaX_concave_1 hx2_nn h5.1 h5.2
      (by rw [← hrot]; simpa [pickI] using step4 false c6)
      (by rw [← hrot]; simpa [pickI] using step4 true c6)
  have hscaled : 0 < deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3)
      ((s : ℝ) * x4) ((s : ℝ) * x5) ((s : ℝ) * x6) := by
    have hrot : ∀ u, deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3) ((s : ℝ) * x4) ((s : ℝ) *
      x5) u =
        deltaX u ((s : ℝ) * x1) ((s : ℝ) * x5) ((s : ℝ) * x3) ((s : ℝ) * x4) ((s : ℝ) * x2) := by
      intro u; unfold deltaX; ring
    rw [hrot]
    exact deltaX_concave_1 hx3_nn h6.1 h6.2
      (by rw [← hrot]; simpa [pickI] using step5 false)
      (by rw [← hrot]; simpa [pickI] using step5 true)
  have hhom : deltaX ((s : ℝ) * x1) ((s : ℝ) * x2) ((s : ℝ) * x3) ((s : ℝ) * x4) ((s : ℝ) * x5) ((s
    : ℝ) * x6) =
      (s : ℝ) ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  rw [hhom] at hscaled
  exact (mul_pos_iff_of_pos_left (pow_pos hs_pos 3)).mp hscaled

theorem deltaY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_bounds_252 h1; have hx2 := sq_bounds_252 h2; have hx3 := sq_bounds_252 h3
  have hx4 := sq_bounds_252 h4; have hx5 := sq_bounds_252 h5; have hx6 := sq_bounds_252 h6
  exact deltaX_pos_of_corners_int 625 2500 3969 2500 3969 2500 3969 2500 3969 2500 3969 2500 3969
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    ⟨by push_cast; linarith [hx1.1], by push_cast; linarith [hx1.2]⟩ ⟨by push_cast; linarith
      [hx2.1], by push_cast; linarith [hx2.2]⟩
    ⟨by push_cast; linarith [hx3.1], by push_cast; linarith [hx3.2]⟩ ⟨by push_cast; linarith
      [hx4.1], by push_cast; linarith [hx4.2]⟩
    ⟨by push_cast; linarith [hx5.1], by push_cast; linarith [hx5.2]⟩ ⟨by push_cast; linarith
      [hx6.1], by push_cast; linarith [hx6.2]⟩

theorem deltaY_pos_of_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_bounds_of (by norm_num) h1.1 h1.2 (by norm_num) (by norm_num) (c := 40000 / 10000)
    (d := 63504 / 10000)
  have hx2 := sq_bounds_of (by norm_num) h2.1 h2.2 (by norm_num) (by norm_num) (c := 40000 / 10000)
    (d := 63504 / 10000)
  have hx3 := sq_bounds_of (by norm_num) h3.1 h3.2 (by norm_num) (by norm_num) (c := 40000 / 10000)
    (d := 63504 / 10000)
  have hx4 := sq_bounds_of (by norm_num) h4.1 h4.2 (by norm_num) (by norm_num) (c := 40000 / 10000)
    (d := 63504 / 10000)
  have hx5 := sq_bounds_of (by norm_num) h5.1 h5.2 (by norm_num) (by norm_num) (c := 63504 / 10000)
    (d := 90601 / 10000)
  have hx6 := sq_bounds_of (by norm_num) h6.1 h6.2 (by norm_num) (by norm_num) (c := 40000 / 10000)
    (d := 63504 / 10000)
  exact deltaX_pos_of_corners_int 10000 40000 63504 40000 63504 40000 63504 40000 63504 63504 90601
    40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    ⟨by push_cast; linarith [hx1.1], by push_cast; linarith [hx1.2]⟩ ⟨by push_cast; linarith
      [hx2.1], by push_cast; linarith [hx2.2]⟩
    ⟨by push_cast; linarith [hx3.1], by push_cast; linarith [hx3.2]⟩ ⟨by push_cast; linarith
      [hx4.1], by push_cast; linarith [hx4.2]⟩
    ⟨by push_cast; linarith [hx5.1], by push_cast; linarith [hx5.2]⟩ ⟨by push_cast; linarith
      [hx6.1], by push_cast; linarith [hx6.2]⟩

theorem deltaY_pos_of_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ Real.sqrt 8)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hx1 := sq_bounds_252 h1; have hx2 := sq_bounds_252 h2; have hx3 := sq_bounds_252 h3
  have hx4 := sq_bounds_of (by norm_num) h4.1 h4.2 (by norm_num) hs8sq.le (c := 3969 / 625) (d := 8)
  have hx5 := sq_bounds_of (by norm_num) h5.1 h5.2 (by norm_num) hs8sq.le (c := 3969 / 625) (d := 8)
  have hx6 := sq_bounds_252 h6
  exact deltaX_pos_of_corners_int 625 2500 3969 2500 3969 2500 3969 3969 5000 3969 5000 2500 3969
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    ⟨by push_cast; linarith [hx1.1], by push_cast; linarith [hx1.2]⟩ ⟨by push_cast; linarith
      [hx2.1], by push_cast; linarith [hx2.2]⟩
    ⟨by push_cast; linarith [hx3.1], by push_cast; linarith [hx3.2]⟩ ⟨by push_cast; linarith
      [hx4.1], by push_cast; linarith [hx4.2]⟩
    ⟨by push_cast; linarith [hx5.1], by push_cast; linarith [hx5.2]⟩ ⟨by push_cast; linarith
      [hx6.1], by push_cast; linarith [hx6.2]⟩

/-! ## 3. LP #090 `5735387903` (1-leaf 6D BernPoly!) -/

theorem lpStmt_5735387903 : lpIneqStatement_090 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  have h252 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h20, h252] at h1 h2 h3 h4 h5 h6
  have hx1 := sq_bounds_252 h1
  have hx2 := sq_bounds_252 h2
  have hx3 := sq_bounds_252 h3
  have hx4 := sq_bounds_252 h4
  have hx5 := sq_bounds_252 h5
  have hx6 := sq_bounds_252 h6
  let t : Fin 6 → ℝ := ![
    (625 * (y1 * y1) - 2500) / 1469, (625 * (y2 * y2) - 2500) / 1469,
    (625 * (y3 * y3) - 2500) / 1469, (625 * (y4 * y4) - 2500) / 1469,
    (625 * (y5 * y5) - 2500) / 1469, (625 * (y6 * y6) - 2500) / 1469]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := unit_fin6_mem
    (unit_box_mem (by norm_num) (by linarith [hx1.1]) (by linarith [hx1.2]))
    (unit_box_mem (by norm_num) (by linarith [hx2.1]) (by linarith [hx2.2]))
    (unit_box_mem (by norm_num) (by linarith [hx3.1]) (by linarith [hx3.2]))
    (unit_box_mem (by norm_num) (by linarith [hx4.1]) (by linarith [hx4.2]))
    (unit_box_mem (by norm_num) (by linarith [hx5.1]) (by linarith [hx5.2]))
    (unit_box_mem (by norm_num) (by linarith [hx6.1]) (by linarith [hx6.2]))
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_LP5735 degs_LP5735 tree_LP5735 hdegs_LP5735
    hcert_LP5735 t ht
  simp only [ps_LP5735, List.mem_singleton] at hp; subst hp
  have hev : evalPoly p_LP5735_0 t =
      (10000 * 625 ^ 4 : ℝ) *
        ((7643 / 10000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
          delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
    simp only [p_LP5735_0, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
      c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
      deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos
  have htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      (7643 / 10000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) :=
    sub_pos.mp ((mul_pos_iff_of_pos_left (by norm_num)).mp hpos)
  have hpi := Real.pi_gt_d6
  exact dihY_gt_of_tan2_half (c := 7643 / 10000) (r := 751 / 2000) (θ := (0.852 : ℝ))
    (by linarith) (by norm_num) htan (by norm_num) (by norm_num) (by norm_num) (by linarith)

theorem nliLp_5735387903 : lpIneqProp "5735387903" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5735387903" ∈ lpIneqIds)]
  exact lpStmt_5735387903

/-! ## 4. `NliBanks2` Replacement (`BIX6652`, `BIX1738`, `BIX7080`, `TADIAMB`) -/

private theorem bix_delta_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ Real.sqrt 8)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_bounds_hmp h1l h1h; have hx2 := sq_bounds_2s8 h2l h2h; have hx3 := sq_bounds_2s8
    h3l h3h
  have hx4 := sq_bounds_2s8 h4l h4h; have hx5 := sq_bounds_2s8 h5l h5h; have hx6 := sq_bounds_2s8
    h6l h6h
  exact deltaX_pos_of_corners_int 1000 6068 7027 4000 8000 4000 8000 4000 8000 4000 8000 4000 8000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
    ⟨by push_cast; linarith [hx1.1], by push_cast; linarith [hx1.2]⟩ ⟨by push_cast; linarith
      [hx2.1], by push_cast; linarith [hx2.2]⟩
    ⟨by push_cast; linarith [hx3.1], by push_cast; linarith [hx3.2]⟩ ⟨by push_cast; linarith
      [hx4.1], by push_cast; linarith [hx4.2]⟩
    ⟨by push_cast; linarith [hx5.1], by push_cast; linarith [hx5.2]⟩ ⟨by push_cast; linarith
      [hx6.1], by push_cast; linarith [hx6.2]⟩

theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hx1 := sq_bounds_hmp h1l h1h
  have hx2 := sq_bounds_2s8 h2l h2h
  have hx3 := sq_bounds_2s8 h3l h3h
  have hx4 := sq_bounds_2s8 h4l h4h
  have hx5 := sq_bounds_2s8 h5l h5h
  have hx6 := sq_bounds_2s8 h6l h6h
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 4000) / 4000,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := unit_fin6_mem
    (unit_box_mem (by norm_num) (by linarith [hx1.1]) (by linarith [hx1.2]))
    (unit_box_mem (by norm_num) (by linarith [hx2.1]) (by linarith [hx2.2]))
    (unit_box_mem (by norm_num) (by linarith [hx3.1]) (by linarith [hx3.2]))
    (unit_box_mem (by norm_num) (by linarith [hx4.1]) (by linarith [hx4.2]))
    (unit_box_mem (by norm_num) (by linarith [hx5.1]) (by linarith [hx5.2]))
    (unit_box_mem (by norm_num) (by linarith [hx6.1]) (by linarith [hx6.2]))
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX6652_dih degs_BIX6652_dih tree_BIX6652_dih
    hdegs_BIX6652_dih hcert_BIX6652_dih t ht
  simp only [ps_BIX6652_dih, List.mem_singleton] at hp'; subst hp'
  have hev : evalPoly p_BIX6652_dih t =
      (1000 ^ 4 : ℝ) *
        (4 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
          delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
    simp only [p_BIX6652_dih, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
      c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
      deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos
  have htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      4 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) :=
    sub_pos.mp ((mul_pos_iff_of_pos_left (by norm_num)).mp hpos)
  have hd := bix_delta_pos h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 4) (r := 619 / 1000) (θ := (2.8 : ℝ))
    (by linarith) hd (Or.inr htan) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
      linarith)

theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have h4s8 : y4 ≤ Real.sqrt 8 := by
    have : (2.6508 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hx1 := sq_bounds_hmp h1l h1h
  have hx2 := sq_bounds_2s8 h2l h2h
  have hx3 := sq_bounds_2s8 h3l h3h
  have hx4 := sq_bounds_of (by norm_num) h4l (by linarith : y4 ≤ 2.6508) (by norm_num) (by norm_num)
    (c := 4) (d := 7027 / 1000)
  have hx5 := sq_bounds_2s8 h5l h5h
  have hx6 := sq_bounds_2s8 h6l h6h
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 4000) / 4000,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 3027,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := unit_fin6_mem
    (unit_box_mem (by norm_num) (by linarith [hx1.1]) (by linarith [hx1.2]))
    (unit_box_mem (by norm_num) (by linarith [hx2.1]) (by linarith [hx2.2]))
    (unit_box_mem (by norm_num) (by linarith [hx3.1]) (by linarith [hx3.2]))
    (unit_box_mem (by norm_num) (by linarith [hx4.1]) (by linarith [hx4.2]))
    (unit_box_mem (by norm_num) (by linarith [hx5.1]) (by linarith [hx5.2]))
    (unit_box_mem (by norm_num) (by linarith [hx6.1]) (by linarith [hx6.2]))
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX1738 degs_BIX1738 tree_BIX1738 hdegs_BIX1738
    hcert_BIX1738 t ht
  simp only [ps_BIX1738, List.mem_cons, List.not_mem_nil, or_false] at hp'
  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        (73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    rcases hp' with rfl | rfl
    · left
      have hev : evalPoly p_BIX1738_d4 t = (1000 ^ 4 : ℝ) * delta4Y y1 y2 y3 y4 y5 y6 := by
        simp only [p_BIX1738_d4, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pLin,
          c_evalPoly_pDeltaX4,
          t, delta4Y, yOfX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
    · right
      have hev : evalPoly p_BIX1738_tan t =
          (100 * 1000 ^ 4 : ℝ) *
            ((73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
              delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
        simp only [p_BIX1738_tan, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
          c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
          deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; exact sub_pos.mp ((mul_pos_iff_of_pos_left (by norm_num)).mp hpos)
  have hd := bix_delta_pos h1l h1h h2l h2h h3l h3h h4l h4s8 h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 73 / 100) (r := 37 / 100) (θ := (2.3 : ℝ))
    (by linarith) hd hdisj (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have h2ge2 : (2 : ℝ) ≤ y2 := by linarith
  have hx1 := sq_bounds_hmp h1l h1h
  have hx2 := sq_bounds_of (by norm_num) (by linarith : (2.4635 : ℝ) ≤ y2) h2h (by norm_num)
    hs8sq.le (c := 6068 / 1000) (d := 8)
  have hx3 := sq_bounds_2s8 h3l h3h
  have hx4 := sq_bounds_2s8 h4l h4h
  have hx5 := sq_bounds_2s8 h5l h5h
  have hx6 := sq_bounds_2s8 h6l h6h
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 6068) / 1932,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := unit_fin6_mem
    (unit_box_mem (by norm_num) (by linarith [hx1.1]) (by linarith [hx1.2]))
    (unit_box_mem (by norm_num) (by linarith [hx2.1]) (by linarith [hx2.2]))
    (unit_box_mem (by norm_num) (by linarith [hx3.1]) (by linarith [hx3.2]))
    (unit_box_mem (by norm_num) (by linarith [hx4.1]) (by linarith [hx4.2]))
    (unit_box_mem (by norm_num) (by linarith [hx5.1]) (by linarith [hx5.2]))
    (unit_box_mem (by norm_num) (by linarith [hx6.1]) (by linarith [hx6.2]))
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX7080 degs_BIX7080 tree_BIX7080 hdegs_BIX7080
    hcert_BIX7080 t ht
  simp only [ps_BIX7080, List.mem_cons, List.not_mem_nil, or_false] at hp'
  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        (73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    rcases hp' with rfl | rfl
    · left
      have hev : evalPoly p_BIX7080_d4 t = (1000 ^ 4 : ℝ) * delta4Y y1 y2 y3 y4 y5 y6 := by
        simp only [p_BIX7080_d4, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pLin,
          c_evalPoly_pDeltaX4,
          t, delta4Y, yOfX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; exact (mul_pos_iff_of_pos_left (by norm_num)).mp hpos
    · right
      have hev : evalPoly p_BIX7080_tan t =
          (100 * 1000 ^ 4 : ℝ) *
            ((73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
              delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
        simp only [p_BIX7080_tan, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
          c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
          deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; exact sub_pos.mp ((mul_pos_iff_of_pos_left (by norm_num)).mp hpos)
  have hd := bix_delta_pos h1l h1h h2ge2 h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 73 / 100) (r := 37 / 100) (θ := (2.3 : ℝ))
    (by linarith) hd hdisj (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hx1 := sq_bounds_of (by norm_num) (by linarith : (2.6508 : ℝ) ≤ y1) h1h (by norm_num)
    hs8sq.le (c := 7026 / 1000) (d := 8)
  have hx2 := sq_bounds_of (by norm_num) (by linarith : (2.6508 : ℝ) ≤ y2) h2h (by norm_num)
    hs8sq.le (c := 7026 / 1000) (d := 8)
  have hx3 := sq_bounds_2s8 h3l h3h
  have hx4 := sq_bounds_2s8 h4l h4h
  have hx5 := sq_bounds_2s8 h5l h5h
  have hx6 := sq_bounds_2s8 h6l h6h
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 7026) / 974, (1000 * (y2 * y2) - 7026) / 974,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := unit_fin6_mem
    (unit_box_mem (by norm_num) (by linarith [hx1.1]) (by linarith [hx1.2]))
    (unit_box_mem (by norm_num) (by linarith [hx2.1]) (by linarith [hx2.2]))
    (unit_box_mem (by norm_num) (by linarith [hx3.1]) (by linarith [hx3.2]))
    (unit_box_mem (by norm_num) (by linarith [hx4.1]) (by linarith [hx4.2]))
    (unit_box_mem (by norm_num) (by linarith [hx5.1]) (by linarith [hx5.2]))
    (unit_box_mem (by norm_num) (by linarith [hx6.1]) (by linarith [hx6.2]))
  have hdel : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    deltaX_pos_of_corners_int 1000 7026 8000 7026 8000 4000 8000 4000 8000 4000 8000 4000 8000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
      ⟨by push_cast; linarith [hx1.1], by push_cast; linarith [hx1.2]⟩ ⟨by push_cast; linarith
        [hx2.1], by push_cast; linarith [hx2.2]⟩
      ⟨by push_cast; linarith [hx3.1], by push_cast; linarith [hx3.2]⟩ ⟨by push_cast; linarith
        [hx4.1], by push_cast; linarith [hx4.2]⟩
      ⟨by push_cast; linarith [hx5.1], by push_cast; linarith [hx5.2]⟩ ⟨by push_cast; linarith
        [hx6.1], by push_cast; linarith [hx6.2]⟩
  have hrho : 8 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) <
      rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_TADIAMB_rad2 degs_TADIAMB_rad2 tree_TADIAMB_rad2
      hdegs_TADIAMB_rad2 hcert_TADIAMB_rad2 t ht
    simp only [ps_TADIAMB_rad2, List.mem_singleton] at hp'; subst hp'
    have hev : evalPoly p_TADIAMB_rad2 t =
        (1000 ^ 4 : ℝ) *
          (rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
            8 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
      simp only [p_TADIAMB_rad2, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pRhoX,
        c_evalPoly_pDeltaX, c_evalPoly_pLin, t, rhoX, deltaX,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hev] at hpos; exact sub_pos.mp ((mul_pos_iff_of_pos_left (by norm_num)).mp hpos)
  unfold yOfX rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Kepler.Nli.Backport3.Backport3PolyClose
