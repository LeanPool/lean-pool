/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: NliHminus, NliBanks, NliBanks3, NliQitnpea, NliBanks4
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-!
Kepler.NliHminus — W2 lane `nli-unknown-w2`, task W2-0.

`hminus` is the Marchal root (`pack_defs.hl:153`): the unique `x ∈ [1.2, 1.3)`
with `marchalQuartic x = lmfun x`.  The repository only exposed
`1.2 ≤ hminus` (`mi_hminus_prop.1`); several bank entries in the rad2 family
need the five-digit envelope `1.2313664 ≤ hminus` (equivalently
`6.0650528 ≤ 4·hminus²`, the `x1 = 4·hminus²` box edge).
-/

@[expose] public section

/-! ### Section: `NliHminus` -/
section
namespace Kepler.NliHminus
open Kepler.Text

/-- On the left of the Marchal root the quartic stays strictly below the
linear cap: `marchalQuartic h < lmfun h` for `h ∈ [1.2, 1.2313664]`. -/
private theorem marchalQuartic_lt_lmfun {h : ℝ} (h1 : 1.2 ≤ h) (h2 : h ≤ 1.2313664) :
    marchalQuartic h < lmfun h := by
  have hs_lo : (1.41421356 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt 2 < 1.41421357 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have a : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
    have b : (0 : ℝ) < hplus - 1 := by rw [hplus]; norm_num
    positivity
  have hDge : (1.41421356 - 1) * 5 * (hplus - 1) ≤ (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have b : (0 : ℝ) < 5 * (hplus - 1) := by rw [hplus]; norm_num
    nlinarith [hs_lo]
  have hB : (0 : ℝ) < hplus - h := by rw [hplus]; linarith
  have hC : (0 : ℝ) < 17 * h - 9 * h ^ 2 - 3 := by
    have hprod : (0 : ℝ) ≤ (h - 1.2) * (1.2313664 - h) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hE : (0 : ℝ) < h0 - h := by rw [h0]; linarith
  have hE1 : (0 : ℝ) < h0 - 1 := by rw [h0]; norm_num
  have hmq : marchalQuartic h =
      (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) /
        ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) := by
    unfold marchalQuartic
    have e : (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3)
        = (Real.sqrt 2 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) := by ring
    rw [e]
  have hlm : lmfun h = (h0 - h) / (h0 - 1) := by
    unfold lmfun
    split_ifs with hlt
    · rfl
    · rw [h0] at hlt; linarith
  have hkey : (0 : ℝ) < (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1)) -
      (1.41421357 - h) * (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) := by
    rw [show h0 = (1.26 : ℝ) from rfl, show hplus = (1.3254 : ℝ) from rfl]
    have ht0 : (0 : ℝ) ≤ 1.2313664 - h := by linarith
    have htT : 1.2313664 - h ≤ 0.0313664 := by linarith
    have h2t : (1.2313664 - h) ^ 2 ≤ 0.0313664 * (1.2313664 - h) := by nlinarith
    have h3t : (1.2313664 - h) ^ 3 ≤ 0.0313664 ^ 2 * (1.2313664 - h) := by nlinarith
    have h4t : (0 : ℝ) ≤ (1.2313664 - h) ^ 4 := by positivity
    nlinarith [ht0, htT, h2t, h3t, h4t]
  rw [hmq, hlm, div_lt_div_iff₀ hD hE1]
  have hBCE : (0 : ℝ) < (hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1) :=
    mul_pos (mul_pos hB hC) hE1
  have hp : (Real.sqrt 2 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1))
      < (1.41421357 - h) * ((hplus - h) * (17 * h - 9 * h ^ 2 - 3) * (h0 - 1)) :=
    mul_lt_mul_of_pos_right (by linarith) hBCE
  have hDge' : (h0 - h) * ((1.41421356 - 1) * 5 * (hplus - 1))
      ≤ (h0 - h) * ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) :=
    mul_le_mul_of_nonneg_left hDge hE.le
  linarith [hp, hDge', hkey]

/-- W2-0: the five-digit Marchal envelope `1.2313664 ≤ hminus`. -/
theorem hminus_ge_12313664 : (1.2313664 : ℝ) ≤ hminus := by
  obtain ⟨h1, -, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push Not at hcon
  have hlt := marchalQuartic_lt_lmfun (h := hminus) h1 (le_of_lt hcon)
  rw [hspec] at hlt
  exact absurd hlt (lt_irrefl _)

/-- Consumed form of W2-0: `6.0650528 ≤ 4·hminus² = (2·hminus)²`
(the rational `x1 = y1²` lower edge of the critical `y1` slot). -/
theorem four_hminus_sq_ge : (6.0650528 : ℝ) ≤ 4 * hminus ^ 2 := by
  have h := hminus_ge_12313664
  have hpos : (0 : ℝ) < hminus := by linarith
  nlinarith [sq_nonneg (hminus - 1.2313664)]

/-! ## `deltaX` positivity: the concavity kit -/

private theorem min_le_of_concave_diff (a b t fa fb ft diff : ℝ)
    (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) (hdiff : 0 ≤ diff)
    (hkey : ft - ((b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb) = diff) :
    min fa fb ≤ ft := by
  have hba : (0 : ℝ) < b - a := by linarith
  have h0 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith) hba.le
  have h1 : (b - t) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hmin : min fa fb ≤ (b - t) / (b - a) * fa + (1 - (b - t) / (b - a)) * fb := by
    nlinarith [min_le_left fa fb, min_le_right fa fb]
  linarith

theorem dX_concave_1 (x2 x3 x4 x5 x6 : ℝ) (hx4 : 0 < x4)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤
      deltaX t x2 x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x4 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx4.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_2 (x1 x3 x4 x5 x6 : ℝ) (hx5 : 0 < x5)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 a x3 x4 x5 x6) (deltaX x1 b x3 x4 x5 x6) ≤
      deltaX x1 t x3 x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x5 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx5.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_3 (x1 x2 x4 x5 x6 : ℝ) (hx6 : 0 < x6)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 a x4 x5 x6) (deltaX x1 x2 b x4 x5 x6) ≤
      deltaX x1 x2 t x4 x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x6 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx6.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_4 (x1 x2 x3 x5 x6 : ℝ) (hx1 : 0 < x1)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 a x5 x6) (deltaX x1 x2 x3 b x5 x6) ≤
      deltaX x1 x2 x3 t x5 x6 :=
  min_le_of_concave_diff a b t _ _ _ (x1 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx1.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_5 (x1 x2 x3 x4 x6 : ℝ) (hx2 : 0 < x2)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 a x6) (deltaX x1 x2 x3 x4 b x6) ≤
      deltaX x1 x2 x3 x4 t x6 :=
  min_le_of_concave_diff a b t _ _ _ (x2 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx2.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

theorem dX_concave_6 (x1 x2 x3 x4 x5 : ℝ) (hx3 : 0 < x3)
    (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    min (deltaX x1 x2 x3 x4 x5 a) (deltaX x1 x2 x3 x4 x5 b) ≤
      deltaX x1 x2 x3 x4 x5 t :=
  min_le_of_concave_diff a b t _ _ _ (x3 * (t - a) * (b - t)) hat htb hab
    (mul_nonneg (mul_nonneg hx3.le (by linarith)) (by linarith))
    (by have hba : b - a ≠ 0 := by linarith
        field_simp; unfold deltaX; ring)

private def deltaXZ (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

private theorem deltaXZ_cast_div (z1 z2 z3 z4 z5 z6 : Int) :
    (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) / (25000000 : ℝ) ^ 3 =
      deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
  unfold deltaXZ deltaX
  push_cast
  ring

private theorem dX_corners_ge :
    ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (100 : Int) * 25000000 ^ 3 ≤
        deltaXZ (if b1 then 151626320 else 175668516) (if b2 then 100000000 else 200000000)
          (if b3 then 144000000 else 200000000) (if b4 then 100000000 else 200000000)
          (if b5 then 100000000 else 200000000) (if b6 then 100000000 else 200000000) := by
  decide

/-- `deltaX ≥ 100` on `[6.0650528, 7.02674064] × [4, 8] × [5.76, 8] × [4, 8]³`
(64 rational corners via scaled integer `decide`). -/
theorem dX_box_ge (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 6.0650528 ≤ x1) (h1h : x1 ≤ 7.02674064)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 8)
    (h3l : 5.76 ≤ x3) (h3h : x3 ≤ 8)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 8)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 8)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 8) :
    (100 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  let c1 (b : Bool) : ℝ := if b then 6.0650528 else 7.02674064
  let c3 (b : Bool) : ℝ := if b then 5.76 else 8
  let c24 (b : Bool) : ℝ := if b then 4 else 8
  have hc : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) (c24 b5) (c24 b6) := by
    intro b1 b2 b3 b4 b5 b6
    let z1 : Int := if b1 then 151626320 else 175668516
    let z2 : Int := if b2 then 100000000 else 200000000
    let z3 : Int := if b3 then 144000000 else 200000000
    let z4 : Int := if b4 then 100000000 else 200000000
    let z5 : Int := if b5 then 100000000 else 200000000
    let z6 : Int := if b6 then 100000000 else 200000000
    have hz : ((100 * 25000000 ^ 3 : Int) : ℝ) ≤ (deltaXZ z1 z2 z3 z4 z5 z6 : ℝ) :=
      Int.cast_le.mpr (dX_corners_ge b1 b2 b3 b4 b5 b6)
    have hd : (100 : ℝ) ≤ deltaX ((z1 : ℝ) / 25000000) ((z2 : ℝ) / 25000000) ((z3 : ℝ) / 25000000)
        ((z4 : ℝ) / 25000000) ((z5 : ℝ) / 25000000) ((z6 : ℝ) / 25000000) := by
      rw [← deltaXZ_cast_div, le_div_iff₀ (by positivity)]
      push_cast at hz
      norm_num at hz ⊢
      linarith
    have e1 : (z1 : ℝ) / 25000000 = c1 b1 := by cases b1 <;> norm_num [z1, c1]
    have e2 : (z2 : ℝ) / 25000000 = c24 b2 := by cases b2 <;> norm_num [z2, c24]
    have e3 : (z3 : ℝ) / 25000000 = c3 b3 := by cases b3 <;> norm_num [z3, c3]
    have e4 : (z4 : ℝ) / 25000000 = c24 b4 := by cases b4 <;> norm_num [z4, c24]
    have e5 : (z5 : ℝ) / 25000000 = c24 b5 := by cases b5 <;> norm_num [z5, c24]
    have e6 : (z6 : ℝ) / 25000000 = c24 b6 := by cases b6 <;> norm_num [z6, c24]
    rwa [e1, e2, e3, e4, e5, e6] at hd
  have hpos24 : ∀ (b : Bool), 0 < c24 b := fun b => by cases b <;> norm_num [c24]
  have hpos3 : ∀ (b : Bool), 0 < c3 b := fun b => by cases b <;> norm_num [c3]
  have h6 : ∀ b1 b2 b3 b4 b5 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) (c24 b5) x6 := fun b1 b2 b3 b4 b5 =>
    le_trans (le_min (hc b1 b2 b3 b4 b5 true) (hc b1 b2 b3 b4 b5 false))
      (dX_concave_6 _ _ _ _ _ (hpos3 b3) 4 8 x6 h6l h6h (by norm_num))
  have h5 : ∀ b1 b2 b3 b4 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) (c24 b4) x5 x6 := fun b1 b2 b3 b4 =>
    le_trans (le_min (h6 b1 b2 b3 b4 true) (h6 b1 b2 b3 b4 false))
      (dX_concave_5 _ _ _ _ _ (hpos24 b2) 4 8 x5 h5l h5h (by norm_num))
  have h4 : ∀ b1 b2 b3 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) (c3 b3) x4 x5 x6 := fun b1 b2 b3 =>
    le_trans (le_min (h5 b1 b2 b3 true) (h5 b1 b2 b3 false))
      (dX_concave_4 _ _ _ _ _ (by cases b1 <;> norm_num [c1]) 4 8 x4 h4l h4h (by norm_num))
  have h3 : ∀ b1 b2 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) (c24 b2) x3 x4 x5 x6 := fun b1 b2 =>
    le_trans (le_min (h4 b1 b2 true) (h4 b1 b2 false))
      (dX_concave_3 _ _ _ _ _ (by linarith) 5.76 8 x3 h3l h3h (by norm_num))
  have h2 : ∀ b1 : Bool,
      (100 : ℝ) ≤ deltaX (c1 b1) x2 x3 x4 x5 x6 := fun b1 =>
    le_trans (le_min (h3 b1 true) (h3 b1 false))
      (dX_concave_2 _ _ _ _ _ (by linarith) 4 8 x2 h2l h2h (by norm_num))
  exact le_trans (le_min (h2 true) (h2 false))
    (dX_concave_1 _ _ _ _ _ (by linarith) 6.0650528 7.02674064 x1 h1l h1h (by norm_num))

end Kepler.NliHminus
end

/-! ### Section: `NliBanks3` -/
section
/-!
Kepler.NliBanks3 — W2 lane `nli-unknown-w2`, task W2-1.

Four `rad2` bank entries of the `TADIAMB` family are closed through the W1
template: with `H = rhoX − 8·deltaX`, `rad2X > 2` is `H > 0`, and `H` is
increasing along every axis on the rational super-box
`x1 ∈ [6.0650528, 7.02674064]`, `x2 … x6 ∈ [4, 8]`.
-/

namespace Kepler.NliBanks3
open Kepler.Text
open Kepler.NliHminus

/-! ## Scalar box helpers (`y ↦ x = y²`) -/

theorem sq_ge_sq (y lo : ℝ) (hl : 0 ≤ lo) (h : lo ≤ y) : lo ^ 2 ≤ y * y := by
  nlinarith

theorem sq_ge_4 (y : ℝ) (h : 2 ≤ y) : (4 : ℝ) ≤ y * y := by nlinarith

theorem sq_ge_hminus (y : ℝ) (h : 2 * hminus ≤ y) : (6.0650528 : ℝ) ≤ y * y := by
  have h1 : (0 : ℝ) < hminus := by linarith [mi_hminus_prop.1]
  have h4 := Kepler.NliHminus.four_hminus_sq_ge
  nlinarith [sq_nonneg (y - 2 * hminus), sq_nonneg (y + 2 * hminus)]

theorem sq_le_hplus (y : ℝ) (hy : 0 ≤ y) (h : y ≤ 2 * hplus) :
    y * y ≤ 7.02674064 := by
  have hp : hplus = 1.3254 := rfl
  rw [hp] at h
  nlinarith

theorem le_sqrt8 (y : ℝ) (h : y ≤ 2 * hminus) : y ≤ Real.sqrt 8 := by
  have h1 : hminus < 1.3 := mi_hminus_prop.2.1
  have h2 : (2.6 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

theorem sq_le_8 (y : ℝ) (hy : 0 ≤ y) (h : y ≤ Real.sqrt 8) : y * y ≤ 8 := by
  have h8 : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  nlinarith

theorem sq_ge_576 (y : ℝ) (h : 2 * hminus ≤ y) : (5.76 : ℝ) ≤ y * y := by
  have h1 : (1.2 : ℝ) ≤ hminus := mi_hminus_prop.1
  have h0 : (0 : ℝ) < hminus := by linarith
  nlinarith [sq_nonneg (y - 2 * hminus), sq_nonneg (y + 2 * hminus), sq_nonneg hminus]

theorem sq_ge_hplus (y : ℝ) (h : 2 * hplus ≤ y) : (7.02674064 : ℝ) ≤ y * y := by
  have hp : hplus = 1.3254 := rfl
  rw [hp] at h
  nlinarith

/-! ## Axis monotonicity of `H = rhoX − 8·deltaX` -/

private theorem H_mono_step {Ha Hb a b lo : ℝ} (G A : ℝ)
    (hlo : lo ≤ a) (hb : a ≤ b) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hid : Hb - Ha = (b - a) * (G + A * (a + b - 2 * lo))) :
    Ha ≤ Hb :=
  sub_nonneg.mp (hid ▸ mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg hG (mul_nonneg hA (by linarith))))

theorem H_mono_1 (a b x2 x3 x4 x5 x6 : ℝ)
    (ha : (6.0650528 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (7.02674064 : ℝ))
    (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8) (h3 : (5.76 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX a x2 x3 x4 x5 x6 - 8 * deltaX a x2 x3 x4 x5 x6 ≤
      rhoX b x2 x3 x4 x5 x6 - 8 * deltaX b x2 x3 x4 x5 x6 := by
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 5.76 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  have gv : (0 : ℝ) ≤ 8 - x4 := sub_nonneg.mpr h4h
  refine H_mono_step
    (16.5204224 * (8 - x4) + 4.1301056 * (x4 - 4) * (8 - x4) + 14.08 * (x5 - 4)
      + 3.52 * (x4 - 4) * (x6 - 4) + 8 * (x3 - 5.76) * (x5 - 4) + 8 * (x2 - 4) * (x6 - 4)
      + 2 * (x3 - 5.76) * (x4 - 4) * (x6 - 4) + 2 * (x2 - 4) * (x4 - 4) * (x5 - 4))
    (x4 * (8 - x4)) ha hb (by positivity) (mul_nonneg (by linarith) gv) ?_
  unfold rhoX deltaX; ring

theorem H_mono_2 (a b x1 x3 x4 x5 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064) (h3 : (5.76 : ℝ) ≤ x3) (_h3h : x3 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 a x3 x4 x5 x6 - 8 * deltaX x1 a x3 x4 x5 x6 ≤
      rhoX x1 b x3 x4 x5 x6 - 8 * deltaX x1 b x3 x4 x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx3 : (0 : ℝ) ≤ x3 - 5.76 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine H_mono_step
    (16.5204224 * (x6 - 4) + 14.08 * (x4 - 4) + 3.52 * (x5 - 4) * (x6 - 4)
      + 4.1301056 * (x4 - 4) * (x5 - 4) + 8 * (x3 - 5.76) * (x4 - 4)
      + 8 * (x1 - 6.0650528) * (x6 - 4) + 2 * (x3 - 5.76) * (x5 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x4 - 4) * (x5 - 4))
    (x5 * (8 - x5)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h5h)) ?_
  unfold rhoX deltaX; ring

theorem H_mono_3 (a b x1 x2 x4 x5 x6 : ℝ)
    (ha : (5.76 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064) (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8)
    (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (h6h : x6 ≤ 8) :
    rhoX x1 x2 a x4 x5 x6 - 8 * deltaX x1 x2 a x4 x5 x6 ≤
      rhoX x1 x2 b x4 x5 x6 - 8 * deltaX x1 x2 b x4 x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  have gv : (0 : ℝ) ≤ 8 - x6 := sub_nonneg.mpr h6h
  refine H_mono_step
    (14.08 * (8 - x6) + 3.52 * (x6 - 4) * (8 - x6) + 16.5204224 * (x5 - 4)
      + 4.1301056 * (x4 - 4) * (x6 - 4) + 8 * (x2 - 4) * (x4 - 4)
      + 8 * (x1 - 6.0650528) * (x5 - 4) + 2 * (x2 - 4) * (x5 - 4) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x4 - 4) * (x6 - 4))
    (x6 * (8 - x6)) ha hb (by positivity) (mul_nonneg (by linarith) gv) ?_
  unfold rhoX deltaX; ring

theorem H_mono_4 (a b x1 x2 x3 x5 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (h1h : x1 ≤ 7.02674064) (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8)
    (h3 : (5.76 : ℝ) ≤ x3) (_h3h : x3 ≤ 8) (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 x2 x3 a x5 x6 - 8 * deltaX x1 x2 x3 a x5 x6 ≤
      rhoX x1 x2 x3 b x5 x6 - 8 * deltaX x1 x2 x3 b x5 x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 5.76 := sub_nonneg.mpr h3
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine H_mono_step
    (7.268985856 * (x6 - 4) + 14.08 * (x2 - 4) + 8 * (x5 - 4) * (x6 - 4)
      + 4.1301056 * (x3 - 5.76) * (x6 - 4) + 4.1301056 * (x2 - 4) * (x5 - 4)
      + 8 * (x2 - 4) * (x3 - 5.76) + 3.52 * (x1 - 6.0650528) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x3 - 5.76) * (x6 - 4)
      + 2 * (x1 - 6.0650528) * (x2 - 4) * (x5 - 4))
    (x1 * (8 - x1)) ha hb (by positivity) (mul_nonneg (by linarith) (by linarith)) ?_
  unfold rhoX deltaX; ring

theorem H_mono_5 (a b x1 x2 x3 x4 x6 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064) (h2 : (4 : ℝ) ≤ x2) (h2h : x2 ≤ 8)
    (h3 : (5.76 : ℝ) ≤ x3) (_h3h : x3 ≤ 8) (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (h6 : (4 : ℝ) ≤ x6) (_h6h : x6 ≤ 8) :
    rhoX x1 x2 x3 x4 a x6 - 8 * deltaX x1 x2 x3 x4 a x6 ≤
      rhoX x1 x2 x3 x4 b x6 - 8 * deltaX x1 x2 x3 x4 b x6 := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 5.76 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx6 : (0 : ℝ) ≤ x6 - 4 := sub_nonneg.mpr h6
  refine H_mono_step
    (29.075943424 + 16.5204224 * (x3 - 5.76) + 14.08 * (x1 - 6.0650528)
      + 8 * (x4 - 4) * (x6 - 4) + 3.52 * (x2 - 4) * (x6 - 4)
      + 4.1301056 * (x2 - 4) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x3 - 5.76)
      + 2 * (x2 - 4) * (x3 - 5.76) * (x6 - 4) + 2 * (x1 - 6.0650528) * (x2 - 4) * (x4 - 4))
    (x2 * (8 - x2)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h2h)) ?_
  unfold rhoX deltaX; ring

theorem H_mono_6 (a b x1 x2 x3 x4 x5 : ℝ)
    (ha : (4 : ℝ) ≤ a) (hb : a ≤ b) (_hbh : b ≤ (8 : ℝ))
    (h1 : (6.0650528 : ℝ) ≤ x1) (_h1h : x1 ≤ 7.02674064) (h2 : (4 : ℝ) ≤ x2) (_h2h : x2 ≤ 8)
    (h3 : (5.76 : ℝ) ≤ x3) (h3h : x3 ≤ 8) (h4 : (4 : ℝ) ≤ x4) (_h4h : x4 ≤ 8)
    (h5 : (4 : ℝ) ≤ x5) (_h5h : x5 ≤ 8) :
    rhoX x1 x2 x3 x4 x5 a - 8 * deltaX x1 x2 x3 x4 x5 a ≤
      rhoX x1 x2 x3 x4 x5 b - 8 * deltaX x1 x2 x3 x4 x5 b := by
  have gx1 : (0 : ℝ) ≤ x1 - 6.0650528 := sub_nonneg.mpr h1
  have gx2 : (0 : ℝ) ≤ x2 - 4 := sub_nonneg.mpr h2
  have gx3 : (0 : ℝ) ≤ x3 - 5.76 := sub_nonneg.mpr h3
  have gx4 : (0 : ℝ) ≤ x4 - 4 := sub_nonneg.mpr h4
  have gx5 : (0 : ℝ) ≤ x5 - 4 := sub_nonneg.mpr h5
  refine H_mono_step
    (7.268985856 * (x4 - 4) + 16.5204224 * (x2 - 4) + 8 * (x4 - 4) * (x5 - 4)
      + 4.1301056 * (x3 - 5.76) * (x4 - 4) + 3.52 * (x2 - 4) * (x5 - 4)
      + 3.52 * (x1 - 6.0650528) * (x4 - 4) + 8 * (x1 - 6.0650528) * (x2 - 4)
      + 2 * (x2 - 4) * (x3 - 5.76) * (x5 - 4) + 2 * (x1 - 6.0650528) * (x3 - 5.76) * (x4 - 4))
    (x3 * (8 - x3)) ha hb (by positivity) (mul_nonneg (by linarith) (sub_nonneg.mpr h3h)) ?_
  unfold rhoX deltaX; ring

private theorem rad2X_gt2_of_H {x1 x2 x3 x4 x5 x6 : ℝ}
    (hd : (100 : ℝ) ≤ deltaX x1 x2 x3 x4 x5 x6)
    (hH : (0 : ℝ) < rhoX x1 x2 x3 x4 x5 x6 - 8 * deltaX x1 x2 x3 x4 x5 x6) :
    (2 : ℝ) < rad2X x1 x2 x3 x4 x5 x6 := by
  unfold rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- W2-1: `nliRestQITNPEA1_2_2` (rad2 branch; `QITNPEA1` i3=i4=2). -/
theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h3l' : 2 * hplus ≤ y3 := by simpa [bank_QITNPEA1lo] using h3l
  have h3h' : y3 ≤ Real.sqrt 8 := by simpa [bank_QITNPEA1hi] using h3h
  have h4l' : 2 * hplus ≤ y4 := by simpa [bank_QITNPEA1lo] using h4l
  have h4h' : y4 ≤ Real.sqrt 8 := by simpa [bank_QITNPEA1hi] using h4h
  right
  have hx1l : (6.0650528 : ℝ) ≤ y1*y1 := sq_ge_hminus y1 h1l
  have hx1h : y1*y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4 : ℝ) ≤ y2*y2 := sq_ge_4 y2 h2l
  have hx2h : y2*y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3l : (7.02674064 : ℝ) ≤ y3*y3 := sq_ge_hplus y3 h3l'
  have hx3h : y3*y3 ≤ 8 := sq_le_8 y3 (by linarith [mi_hminus_prop.1]) h3h'
  have hx4l : (7.02674064 : ℝ) ≤ y4*y4 := sq_ge_hplus y4 h4l'
  have hx4h : y4*y4 ≤ 8 := sq_le_8 y4 (by linarith [mi_hminus_prop.1]) h4h'
  have hx5l : (4 : ℝ) ≤ y5*y5 := sq_ge_4 y5 h5l
  have hx5h : y5*y5 ≤ 8 := sq_le_8 y5 (by linarith) (le_sqrt8 y5 h5h)
  have hx6l : (4 : ℝ) ≤ y6*y6 := sq_ge_4 y6 h6l
  have hx6h : y6*y6 ≤ 8 := sq_le_8 y6 (by linarith) (le_sqrt8 y6 h6h)
  have hx3w : (5.76 : ℝ) ≤ y3*y3 := by linarith [hx3l]
  have hx4w : (4 : ℝ) ≤ y4*y4 := by linarith [hx4l]
  have s6 := H_mono_6 4 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (by norm_num) hx6l hx6h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5l hx5h
  have s5 := H_mono_5 4 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 (by norm_num) hx5l hx5h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h (by norm_num) (by norm_num)
  have s4 := H_mono_4 7.02674064 (y4*y4) (y1*y1) (y2*y2) (y3*y3) 4 4 (by norm_num) hx4l hx4h
    hx1l hx1h hx2l hx2h hx3w hx3h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 := H_mono_3 7.02674064 (y3*y3) (y1*y1) (y2*y2) 7.02674064 4 4 (by norm_num) hx3l hx3h
    hx1l hx1h hx2l hx2h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
  have s2 := H_mono_2 4 (y2*y2) (y1*y1) 7.02674064 7.02674064 4 4 (by norm_num) hx2l hx2h
    hx1l hx1h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have s1 := H_mono_1 6.0650528 (y1*y1) 4 7.02674064 7.02674064 4 4 (by norm_num) hx1l hx1h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorner : (66 : ℝ) ≤ rhoX 6.0650528 4 7.02674064 7.02674064 4 4 - 8 * deltaX 6.0650528 4
    7.02674064 7.02674064 4 4 := by
    norm_num [rhoX, deltaX]
  exact rad2X_gt2_of_H (dX_box_ge _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5l hx5h hx6l
    hx6h)
    (by linarith [hcorner, s1, s2, s3, s4, s5, s6])

/-- W2-1: `nliRestQITNPEA1_2_1` (rad2 branch; W2-0 unlock, i3=2 i4=1). -/
theorem nliRestQITNPEA1_2_1 : bank_QITNPEA1_2_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h3l' : 2 * hplus ≤ y3 := by simpa [bank_QITNPEA1lo] using h3l
  have h3h' : y3 ≤ Real.sqrt 8 := by simpa [bank_QITNPEA1hi] using h3h
  have h4l' : 2 * hminus ≤ y4 := by simpa [bank_QITNPEA1lo] using h4l
  have h4h' : y4 ≤ 2 * hplus := by simpa [bank_QITNPEA1hi] using h4h
  right
  have hx1l : (6.0650528 : ℝ) ≤ y1*y1 := sq_ge_hminus y1 h1l
  have hx1h : y1*y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4 : ℝ) ≤ y2*y2 := sq_ge_4 y2 h2l
  have hx2h : y2*y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3l : (7.02674064 : ℝ) ≤ y3*y3 := sq_ge_hplus y3 h3l'
  have hx3h : y3*y3 ≤ 8 := sq_le_8 y3 (by linarith [mi_hminus_prop.1]) h3h'
  have hx4l : (6.0650528 : ℝ) ≤ y4*y4 := sq_ge_hminus y4 h4l'
  have hx4h : y4*y4 ≤ 7.02674064 := sq_le_hplus y4 (by linarith [mi_hminus_prop.1, h4l']) h4h'
  have hx5l : (4 : ℝ) ≤ y5*y5 := sq_ge_4 y5 h5l
  have hx5h : y5*y5 ≤ 8 := sq_le_8 y5 (by linarith) (le_sqrt8 y5 h5h)
  have hx6l : (4 : ℝ) ≤ y6*y6 := sq_ge_4 y6 h6l
  have hx6h : y6*y6 ≤ 8 := sq_le_8 y6 (by linarith) (le_sqrt8 y6 h6h)
  have hx3w : (5.76 : ℝ) ≤ y3*y3 := by linarith [hx3l]
  have hx4w : (4 : ℝ) ≤ y4*y4 := by linarith [hx4l]
  have hx4H : y4*y4 ≤ 8 := by linarith [hx4h]
  have s6 := H_mono_6 4 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (by norm_num) hx6l hx6h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4H hx5l hx5h
  have s5 := H_mono_5 4 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 (by norm_num) hx5l hx5h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4H (by norm_num) (by norm_num)
  have s4 := H_mono_4 6.0650528 (y4*y4) (y1*y1) (y2*y2) (y3*y3) 4 4 (by norm_num) hx4l hx4H
    hx1l hx1h hx2l hx2h hx3w hx3h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 := H_mono_3 7.02674064 (y3*y3) (y1*y1) (y2*y2) 6.0650528 4 4 (by norm_num) hx3l hx3h
    hx1l hx1h hx2l hx2h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
  have s2 := H_mono_2 4 (y2*y2) (y1*y1) 7.02674064 6.0650528 4 4 (by norm_num) hx2l hx2h
    hx1l hx1h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have s1 := H_mono_1 6.0650528 (y1*y1) 4 7.02674064 6.0650528 4 4 (by norm_num) hx1l hx1h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorner : (8 : ℝ) ≤ rhoX 6.0650528 4 7.02674064 6.0650528 4 4 - 8 * deltaX 6.0650528 4
    7.02674064 6.0650528 4 4 := by
    norm_num [rhoX, deltaX]
  exact rad2X_gt2_of_H (dX_box_ge _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4H hx5l hx5h hx6l
    hx6h)
    (by linarith [hcorner, s1, s2, s3, s4, s5, s6])

/-- W2-1: `nliRestMKFKQWU` (rad2 branch). -/
theorem nliRestMKFKQWU : bank_MKFKQWU := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hx1l : (6.0650528 : ℝ) ≤ y1*y1 := sq_ge_hminus y1 h1l
  have hx1h : y1*y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (6.0650528 : ℝ) ≤ y2*y2 := sq_ge_hminus y2 h2l
  have hx2h : y2*y2 ≤ 8 := sq_le_8 y2 (by linarith [mi_hminus_prop.1]) h2h
  have hx3l : (6.0650528 : ℝ) ≤ y3*y3 := sq_ge_hminus y3 h3l
  have hx3h : y3*y3 ≤ 8 := sq_le_8 y3 (by linarith [mi_hminus_prop.1]) h3h
  have hx4l : (4 : ℝ) ≤ y4*y4 := sq_ge_4 y4 h4l
  have hx4h : y4*y4 ≤ 8 := sq_le_8 y4 (by linarith) h4h
  have hx5l : (6.0650528 : ℝ) ≤ y5*y5 := sq_ge_hminus y5 h5l
  have hx5h : y5*y5 ≤ 8 := sq_le_8 y5 (by linarith [mi_hminus_prop.1]) h5h
  have hx6l : (6.0650528 : ℝ) ≤ y6*y6 := sq_ge_hminus y6 h6l
  have hx6h : y6*y6 ≤ 8 := sq_le_8 y6 (by linarith [mi_hminus_prop.1]) h6h
  have hx2w : (4 : ℝ) ≤ y2*y2 := by linarith [hx2l]
  have hx3w : (5.76 : ℝ) ≤ y3*y3 := by linarith [hx3l]
  have hx5w : (4 : ℝ) ≤ y5*y5 := by linarith [hx5l]
  have hx6w : (4 : ℝ) ≤ y6*y6 := by linarith [hx6l]
  have s6 := H_mono_6 6.0650528 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (by norm_num) hx6l
    hx6h
    hx1l hx1h hx2w hx2h hx3w hx3h hx4l hx4h hx5w hx5h
  have s5 := H_mono_5 6.0650528 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) 6.0650528 (by norm_num) hx5l
    hx5h
    hx1l hx1h hx2w hx2h hx3w hx3h hx4l hx4h (by norm_num) (by norm_num)
  have s4 := H_mono_4 4 (y4*y4) (y1*y1) (y2*y2) (y3*y3) 6.0650528 6.0650528 (by norm_num) hx4l hx4h
    hx1l hx1h hx2w hx2h hx3w hx3h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s3 := H_mono_3 6.0650528 (y3*y3) (y1*y1) (y2*y2) 4 6.0650528 6.0650528 (by norm_num) hx3l
    hx3h
    hx1l hx1h hx2w hx2h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
  have s2 := H_mono_2 6.0650528 (y2*y2) (y1*y1) 6.0650528 4 6.0650528 6.0650528 (by norm_num) hx2l
    hx2h
    hx1l hx1h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have s1 := H_mono_1 6.0650528 (y1*y1) 6.0650528 6.0650528 4 6.0650528 6.0650528 (by norm_num) hx1l
    hx1h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcorner : (226 : ℝ) ≤ rhoX 6.0650528 6.0650528 6.0650528 4 6.0650528 6.0650528 - 8 * deltaX
    6.0650528 6.0650528 6.0650528 4 6.0650528 6.0650528 := by
    norm_num [rhoX, deltaX]
  exact rad2X_gt2_of_H (dX_box_ge _ _ _ _ _ _ hx1l hx1h hx2w hx2h hx3w hx3h hx4l hx4h hx5w hx5h hx6w
    hx6h)
    (by linarith [hcorner, s1, s2, s3, s4, s5, s6])

end Kepler.NliBanks3
end

/-! ### Section: `NliBanks4` -/
section
/-!
Kepler.NliBanks4 — W2 lane `nli-unknown-w2`, task W2-1 (remaining `rad2` banks).

Five `ZTGIJCF4` instances.  The `H` telescoping kit and the `deltaX ≥ 100`
concavity bound live in `Kepler.NliBanks3` / `Kepler.NliHminus`.
-/

namespace Kepler.NliBanks4
open Kepler.Text
open Kepler.NliBanks3
open Kepler.NliHminus

private theorem ztg_rad2_close {y1 y2 y3 y4 y5 y6 c3 c4 c5 c6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (hx3l : c3 ≤ y3 * y3) (hx3h : y3 * y3 ≤ 8)
    (hx4l : c4 ≤ y4 * y4) (hx4h : y4 * y4 ≤ 8)
    (hx5l : c5 ≤ y5 * y5) (hx5h : y5 * y5 ≤ 8)
    (hx6l : c6 ≤ y6 * y6) (hx6h : y6 * y6 ≤ 8)
    (hc3l : 5.76 ≤ c3) (hc3h : c3 ≤ 8)
    (hc4l : 4 ≤ c4) (hc4h : c4 ≤ 8)
    (hc5l : 4 ≤ c5) (hc5h : c5 ≤ 8)
    (hc6l : 4 ≤ c6) (hc6h : c6 ≤ 8)
    (hcorner : (0 : ℝ) < rhoX 6.0650528 4 c3 c4 c5 c6 - 8 * deltaX 6.0650528 4 c3 c4 c5 c6) :
    (2 : ℝ) < yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  have hx1l : (6.0650528 : ℝ) ≤ y1 * y1 := sq_ge_hminus y1 h1l
  have hx1h : y1 * y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4 : ℝ) ≤ y2 * y2 := sq_ge_4 y2 h2l
  have hx2h : y2 * y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3w : (5.76 : ℝ) ≤ y3 * y3 := le_trans hc3l hx3l
  have hx4w : (4 : ℝ) ≤ y4 * y4 := le_trans hc4l hx4l
  have hx5w : (4 : ℝ) ≤ y5 * y5 := le_trans hc5l hx5l
  have hx6w : (4 : ℝ) ≤ y6 * y6 := le_trans hc6l hx6l
  have s6 := H_mono_6 c6 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) hc6l hx6l hx6h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5w hx5h
  have s5 := H_mono_5 c5 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) c6 hc5l hx5l hx5h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hc6l hc6h
  have s4 := H_mono_4 c4 (y4*y4) (y1*y1) (y2*y2) (y3*y3) c5 c6 hc4l hx4l hx4h
    hx1l hx1h hx2l hx2h hx3w hx3h hc5l hc5h hc6l hc6h
  have s3 := H_mono_3 c3 (y3*y3) (y1*y1) (y2*y2) c4 c5 c6 hc3l hx3l hx3h
    hx1l hx1h hx2l hx2h hc4l hc4h hc5l hc5h hc6l hc6h
  have s2 := H_mono_2 4 (y2*y2) (y1*y1) c3 c4 c5 c6 (by norm_num) hx2l hx2h
    hx1l hx1h hc3l hc3h hc4l hc4h hc5l hc5h hc6l hc6h
  have s1 := H_mono_1 6.0650528 (y1*y1) 4 c3 c4 c5 c6 (by norm_num) hx1l hx1h
    (by norm_num) (by norm_num) hc3l hc3h hc4l hc4h hc5l hc5h hc6l hc6h
  have hd100 : (100 : ℝ) ≤ deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    dX_box_ge _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5w hx5h hx6w hx6h
  unfold yOfX rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

private theorem sq_ge_ztg1 {y : ℝ} (h : bank_ZTGIJCF4lo 1 ≤ y) : (6.0650528 : ℝ) ≤ y * y :=
  sq_ge_hminus y (by simpa [bank_ZTGIJCF4lo] using h)

private theorem sq_ge_ztg0 {y : ℝ} (h : bank_ZTGIJCF4lo 0 ≤ y) : (4 : ℝ) ≤ y * y :=
  sq_ge_4 y (by simpa [bank_ZTGIJCF4lo] using h)

private theorem sq_le_ztg1 {y : ℝ} (hl : bank_ZTGIJCF4lo 1 ≤ y) (hh : y ≤ bank_ZTGIJCF4hi 1) :
    y * y ≤ 8 := by
  have h1 : 2 * hminus ≤ y := by simpa [bank_ZTGIJCF4lo] using hl
  have h2 : y ≤ Real.sqrt 8 := by simpa [bank_ZTGIJCF4hi] using hh
  exact sq_le_8 y (by linarith [mi_hminus_prop.1]) h2

private theorem sq_le_ztg0 {y : ℝ} (hl : bank_ZTGIJCF4lo 0 ≤ y) (hh : y ≤ bank_ZTGIJCF4hi 0) :
    y * y ≤ 8 := by
  have h1 : 2 ≤ y := by simpa [bank_ZTGIJCF4lo] using hl
  have h2 : y ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using hh
  exact sq_le_8 y (by linarith) (le_sqrt8 y h2)

/-- W2-1: `nliRestZTGIJCF4_1_1_1_1` (rad2 branch; ZTGIJCF4 1 1 1 1). -/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_1_1_0` (rad2 branch; ZTGIJCF4 1 1 1 0). -/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg0 h6l) (sq_le_ztg0 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_1_0_1` (rad2 branch; ZTGIJCF4 1 1 0 1). -/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg0 h5l) (sq_le_ztg0 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_0_1_1` (rad2 branch; ZTGIJCF4 1 0 1 1). -/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg0 h4l) (sq_le_ztg0 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_0_1_0` (rad2 branch; ZTGIJCF4 1 0 1 0). -/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg0 h4l) (sq_le_ztg0 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg0 h6l) (sq_le_ztg0 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

end Kepler.NliBanks4
end
