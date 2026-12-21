/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

public import LeanPool.Kepler.Nli.Banks.Rest.NliBanks17
public import LeanPool.Kepler.Nli.Certs.Backport3.IxpotpaFlat56Fold

/-!
# Ixpotpa Flat56Close

Kepler.Nli.Backport3.IxpotpaFlat56Close — Zero-Legacy `FlatCore (flat56)` Closure of
`bank_IXPOTPA` (`nliRestIXPOTPA`).

Replaces the entire legacy `TaylorSecond.NLI6.IxpotpaE1.*` + `IxpotpaGlue126` +
`IxpotpaEtaBattery126` + `IxpotpaEtaMono` + `TaylorCert.JetTrace` dependency cone
(`24.47 MiB`, `21` files, `7,299` LOC) with ONLY `232` zero-Mathlib `FlatCore (flat56)`
leaves (`174` `g3` + `58` `eta` + `16` `symPrune`) across 4 3D zones!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Backport3.IxpotpaFlat56Close

open Kepler.Text
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Backport3.IxpotpaFlat56Core
open Kepler.Nli.Backport3.IxpotpaFlat56Cert
open Kepler.Nli.Backport3.IxpotpaFlat56Fold


/-! ## 1. Elementary Helpers (`g3Fun`, `upsX`, `etaY`, Möbius shift, `arctan` lower bound) -/

private theorem sqrt8_eq_two_sqrt2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem le_mul_self_of_le {a y : ℝ} (ha : 0 ≤ a) (h : a ≤ y) : a * a ≤ y * y :=
  mul_le_mul h h ha (le_trans ha h)

private theorem mul_self_le_of_le {y b : ℝ} (hy : 0 ≤ y) (h : y ≤ b) : y * y ≤ b * b :=
  mul_le_mul h h hy (le_trans hy h)

private theorem upsX_pos_slab (y1 a b : ℝ)
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352)
    (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352) :
    0 < upsX (y1 * y1) (a * a) (b * b) := by
  have hx1 : (6.0688 : ℝ) ≤ y1 * y1 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy1l)
  have hx2 : y1 * y1 ≤ (7.0268 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hy1h) (by norm_num)
  have ha1 : (4 : ℝ) ≤ a * a := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hal)
  have ha2 : a * a ≤ (6.069 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hah) (by norm_num)
  have hb1 : (4 : ℝ) ≤ b * b := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hbl)
  have hb2 : b * b ≤ (6.069 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hbh) (by norm_num)
  have hfac : upsX (y1 * y1) (a * a) (b * b) =
      y1 * y1 * (2 * (a * a + b * b) - y1 * y1) - (a * a - b * b) ^ 2 := by
    unfold upsX; ring
  rw [hfac]
  have hm : (6.0688 : ℝ) * (2 * (4 + 4) - 7.0268) ≤ y1 * y1 * (2 * (a * a + b * b) - y1 * y1) :=
    mul_le_mul hx1 (by linarith) (by norm_num) (by linarith)
  have hdiff : (a * a - b * b) ^ 2 ≤ (6.069 - 4 : ℝ) ^ 2 := by nlinarith only [ha1, ha2, hb1, hb2]
  linarith

private theorem etaY_sq_eq_div (y1 a b : ℝ) (hups : 0 < upsX (y1 * y1) (a * a) (b * b)) :
    etaY y1 a b ^ 2 = (y1 * y1) * (a * a) * (b * b) / upsX (y1 * y1) (a * a) (b * b) := by
  unfold etaY etaX
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg y1) (mul_self_nonneg a))
    (mul_self_nonneg b)) hups.le)

private theorem etaY_symm23 (y1 a b : ℝ) : etaY y1 a b = etaY y1 b a := by
  unfold etaY etaX
  have h1 : y1 * y1 * (a * a) * (b * b) = y1 * y1 * (b * b) * (a * a) := by ring
  have h2 : upsX (y1 * y1) (a * a) (b * b) = upsX (y1 * y1) (b * b) (a * a) := by unfold upsX; ring
  rw [h1, h2]

private noncomputable def g3Fun (m y1 a b : ℝ) : ℝ :=
  let x := y1 * y1
  let y := a * a
  let z := b * b
  let ups := 2 * (x * y + x * z + y * z) - (x * x + y * y + z * z)
  let s := Real.sqrt (2 * ups - x * y * z)
  let yzx := y + z - x
  let zxy := z + x - y
  let xyz := x + y - z
  let dx' := Real.arctan ((2 * s - y1 * yzx) * (2 * s + y1 * yzx)⁻¹)
  let dy' := Real.arctan ((2 * s - a * zxy) * (2 * s + a * zxy)⁻¹)
  let dz' := Real.arctan ((2 * s - b * xyz) * (2 * s + b * xyz)⁻¹)
  let numAlx := y * z - 4 * yzx
  let s8s := Real.sqrt 8 * s
  let alx' := Real.arctan ((numAlx - s8s) * (numAlx + s8s)⁻¹)
  let invS8s := (Real.sqrt 8)⁻¹ * s⁻¹
  let aly := Real.arctan ((x * z - 4 * zxy) * invS8s)
  let alz := Real.arctan ((x * y - 4 * xyz) * invS8s)
  let vol := (1 / 12 : ℝ) * s
  let shiftC := -(mm1 / 2) - Real.pi / 500
  let solPart := shiftC - (2 * mm1 / Real.pi) * (2 * (dx' + dy' + dz') + (alx' + aly + alz))
  let lfa := (63 / 13 : ℝ) - (25 / 13 : ℝ) * a
  let lfb := (63 / 13 : ℝ) - (25 / 13 : ℝ) * b
  let lf1 := (63 / 13 : ℝ) - (25 / 13 : ℝ) * y1
  let lfAll := m * (lf1 * dx') + (lfa * dy' + lfb * dz')
  let lfSum := m * lf1 + (lfa + lfb)
  let lfPart := (8 * mm2 / Real.pi) * lfAll + (2 * mm2) * lfSum
  vol + solPart + lfPart - (1 / 125 : ℝ) * dx'

private theorem g3Fun_symm (m y1 a b : ℝ) : g3Fun m y1 a b = g3Fun m y1 b a := by
  unfold g3Fun
  dsimp only
  have h1 : 2 * (y1 * y1 * (a * a) + y1 * y1 * (b * b) + a * a * (b * b)) -
      (y1 * y1 * (y1 * y1) + a * a * (a * a) + b * b * (b * b)) =
      2 * (y1 * y1 * (b * b) + y1 * y1 * (a * a) + b * b * (a * a)) -
      (y1 * y1 * (y1 * y1) + b * b * (b * b) + a * a * (a * a)) := by ring
  have h2 : y1 * y1 * (a * a) * (b * b) = y1 * y1 * (b * b) * (a * a) := by ring
  have h3 : a * a + b * b - y1 * y1 = b * b + a * a - y1 * y1 := by ring
  have h4 : b * b + y1 * y1 - a * a = y1 * y1 + b * b - a * a := by ring
  have h5 : y1 * y1 + a * a - b * b = a * a + y1 * y1 - b * b := by ring
  have h6 : a * a * (b * b) = b * b * (a * a) := by ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

private theorem arctan_mobius_shift {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p * q⁻¹) = Real.pi / 4 + Real.arctan ((p - q) * (p + q)⁻¹) := by
  set u := (p - q) * (p + q)⁻¹
  have hpq : 0 < p + q := by linarith
  have hu_lt : u < 1 := by
    show (p - q) * (p + q)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hpq]; linarith
  have hu_gt : -1 < u := by
    show -1 < (p - q) * (p + q)⁻¹
    rw [← div_eq_mul_inv, lt_div_iff₀ hpq]; linarith
  have ha_lt : Real.arctan u < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono hu_lt
  have ha_gt : -(Real.pi / 4) < Real.arctan u := by
    rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_strictMono hu_gt
  have hθ_lo : -(Real.pi / 2) < Real.pi / 4 + Real.arctan u := by linarith [Real.pi_pos]
  have hθ_hi : Real.pi / 4 + Real.arctan u < Real.pi / 2 := by linarith
  have hcos2 : Real.cos (Real.arctan u) ≠ 0 := ne_of_gt (Real.cos_arctan_pos u)
  have hsin2 : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
    have ht := Real.tan_arctan u; rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos2] at ht; exact ht
  have htan : Real.tan (Real.pi / 4 + Real.arctan u) = p * q⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four, hsin2]
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have h1mu : 1 - u ≠ 0 := by linarith
    have hcancel : (Real.sqrt 2 / 2 * Real.cos (Real.arctan u) +
        Real.sqrt 2 / 2 * (u * Real.cos (Real.arctan u))) /
        (Real.sqrt 2 / 2 * Real.cos (Real.arctan u) -
        Real.sqrt 2 / 2 * (u * Real.cos (Real.arctan u))) = (1 + u) / (1 - u) := by
      field_simp [hs2, hcos2, h1mu]
    rw [hcancel]
    show (1 + (p - q) * (p + q)⁻¹) / (1 - (p - q) * (p + q)⁻¹) = p * q⁻¹
    field_simp [ne_of_gt hpq, ne_of_gt hq]; ring
  rw [← htan, Real.arctan_tan hθ_lo hθ_hi]

private theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]; ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle; linarith

private theorem arctan_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
  have hd : ∀ t : ℝ, HasDerivAt g (1 / (1 + t ^ 2) - (1 - t ^ 2 + t ^ 4 - t ^ 6)) t := by
    intro t
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7)
        (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
      have p1 := hasDerivAt_id t
      have p3 := (hasDerivAt_pow 3 t).div_const 3
      have p5 := (hasDerivAt_pow 5 t).div_const 5
      have p7 := (hasDerivAt_pow 7 t).div_const 7
      have hderiv : (1 : ℝ) - (3 : ℕ) * t ^ (3 - 1) / 3 + (5 : ℕ) * t ^ (5 - 1) / 5 -
          (7 : ℕ) * t ^ (7 - 1) / 7 = 1 - t ^ 2 + t ^ 4 - t ^ 6 := by norm_num
      rw [← hderiv]
      exact ((p1.sub p3).add p5).sub p7
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hdiff : 1 / (1 + t ^ 2) - (1 - t ^ 2 + t ^ 4 - t ^ 6) = t ^ 8 / (1 + t ^ 2) := by
        field_simp [ne_of_gt hpos]; ring
      rw [hdiff]; positivity
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [g, Real.arctan_zero] at h0
  linarith

/-! ## 2. Exact 6D→3D Decomposition & `dihY` Lower Bound -/

private theorem dihXf_mk135_eq (x1 x3 x5 : ℝ) :
    dihXf x1 2 x3 2 x5 2 = dihXf x1 x3 2 2 2 x5 := by
  unfold dihXf
  have hd : deltaX x1 2 x3 2 x5 2 = deltaX x1 x3 2 2 2 x5 := by unfold deltaX; ring
  have hd4 : deltaX4 x1 2 x3 2 x5 2 = deltaX4 x1 x3 2 2 2 x5 := by unfold deltaX4; ring
  rw [hd, hd4]

private theorem gamma23Full8X_eq_split (m x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma23Full8X m x1 x2 x3 x4 x5 x6 =
      (gamma3X m 0 0 0 x1 x2 x6 - 0.008 * dihXf x1 x2 2 2 2 x6) +
      (gamma3X m 0 0 0 x1 x3 x5 - 0.008 * dihXf x1 x3 2 2 2 x5) +
      0.008 * dihXf x1 x2 x3 x4 x5 x6 := by
  change gamma3X m 0 0 0 x1 x2 x6 + gamma3X m 0 0 0 x1 x3 x5 +
      (dihXf x1 x2 x3 x4 x5 x6 - (dihXf x1 x2 2 2 2 x6 + dihXf x1 2 x3 2 x5 2)) * 0.008 = _
  rw [dihXf_mk135_eq]; ring

private theorem dihXf_base_eq (u v w : ℝ) (hu : 0 < u) (hvw : 0 < v + w - u * u)
    (hD : 0 < 2 * upsX (u * u) v w - u * u * v * w) :
    dihXf (u * u) 2 w 2 v 2 =
      Real.arctan (2 * Real.sqrt (2 * upsX (u * u) v w - u * u * v * w) * (u * (v + w - u * u))⁻¹)
        := by
  unfold dihXf
  have hd : deltaX (u * u) 2 w 2 v 2 = 2 * upsX (u * u) v w - u * u * v * w := by unfold deltaX
    upsX; ring
  have hd4 : deltaX4 (u * u) 2 w 2 v 2 = u * u * (v + w - u * u) := by unfold deltaX4; ring
  rw [hd, hd4]
  set D := 2 * upsX (u * u) v w - u * u * v * w
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt (4 * (u * u) * D) = 2 * u * Real.sqrt D := by
    rw [show 4 * (u * u) * D = (2 * u) ^ 2 * D by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (by linarith)]
  rw [hsq, atn2_eq_arctan (mul_pos (by linarith) hs)]
  have hneg : -(u * u * (v + w - u * u)) / (2 * u * Real.sqrt D) =
      -((u * (v + w - u * u)) / (2 * Real.sqrt D)) := by field_simp [ne_of_gt hu, ne_of_gt hs]
  rw [hneg, Real.arctan_neg]
  have ht : 0 < u * (v + w - u * u) / (2 * Real.sqrt D) := div_pos (mul_pos hu hvw) (by linarith)
  have hinv := Real.arctan_inv_of_pos ht
  have hrec : (u * (v + w - u * u) / (2 * Real.sqrt D))⁻¹ =
      2 * Real.sqrt D * (u * (v + w - u * u))⁻¹ := by field_simp [ne_of_gt hu, ne_of_gt hs, ne_of_gt
        hvw]
  rw [hrec] at hinv; linarith

private theorem dihXf_base_sym (u v w : ℝ) :
    dihXf (u * u) v 2 2 2 w = dihXf (u * u) 2 w 2 v 2 := by
  unfold dihXf
  have hd : deltaX (u * u) v 2 2 2 w = deltaX (u * u) 2 w 2 v 2 := by unfold deltaX; ring
  have hd4 : deltaX4 (u * u) v 2 2 2 w = deltaX4 (u * u) 2 w 2 v 2 := by unfold deltaX4; ring
  rw [hd, hd4]

private theorem dihXf_lat_eq (x y z : ℝ) (hD : 0 < 2 * upsX x y z - x * y * z) :
    dihXf 2 y z x 2 2 =
      Real.pi / 2 + Real.arctan ((y * z - 4 * (y + z - x)) *
        ((Real.sqrt 8)⁻¹ * (Real.sqrt (2 * upsX x y z - x * y * z))⁻¹)) := by
  unfold dihXf
  have hd : deltaX 2 y z x 2 2 = 2 * upsX x y z - x * y * z := by unfold deltaX upsX; ring
  have hd4 : deltaX4 2 y z x 2 2 = 4 * (y + z - x) - y * z := by unfold deltaX4; ring
  rw [hd, hd4]
  set D := 2 * upsX x y z - x * y * z
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (4 * 2 * D) = Real.sqrt 8 * Real.sqrt D := by
    rw [show (4 : ℝ) * 2 * D = 8 * D by ring, Real.sqrt_mul (by norm_num)]
  rw [hsq, atn2_eq_arctan (mul_pos hs8 hs)]
  congr 2; field_simp [ne_of_gt hs8, ne_of_gt hs]; ring

private theorem lfun_half_sqrt_sq (u : ℝ) (hu : 0 ≤ u) :
    lfun (Real.sqrt (u * u) * 0.5) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * u := by
  rw [Real.sqrt_mul_self hu]; unfold lfun h0; ring

private theorem gamma3_sub_dih_eq_g3Fun (m y1 a b : ℝ)
    (hy1 : 0 < y1) (ha : 0 < a) (hb : 0 < b)
    (hyzx : 0 < a * a + b * b - y1 * y1) (hzxy : 0 < b * b + y1 * y1 - a * a)
    (hxyz : 0 < y1 * y1 + a * a - b * b)
    (hD : 0 < 2 * upsX (y1 * y1) (a * a) (b * b) - y1 * y1 * (a * a) * (b * b))
    (halx_pos : 0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1)) :
    gamma3X m 0 0 0 (y1 * y1) (a * a) (b * b) -
      0.008 * dihXf (y1 * y1) (a * a) 2 2 2 (b * b) = g3Fun m y1 a b := by
  set x := y1 * y1; set y := a * a; set z := b * b
  set D := 2 * upsX x y z - x * y * z
  set s := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hups_eq : upsX x y z = 2 * (x * y + x * z + y * z) - (x * x + y * y + z * z) := by unfold
    upsX; ring
  have hD_vol : deltaX 2 2 2 x y z = D := by dsimp only [D]; unfold deltaX upsX; ring
  have hD_yxz : 2 * upsX y z x - y * z * x = D := by dsimp only [D]; unfold upsX; ring
  have hD_zxy : 2 * upsX z x y - z * x * y = D := by dsimp only [D]; unfold upsX; ring
  have hdx1 : dihXf x 2 z 2 y 2 =
      Real.pi / 4 + Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) := by
    rw [dihXf_base_eq y1 y z hy1 hyzx hD]
    exact arctan_mobius_shift (by linarith) (mul_pos hy1 hyzx)
  have hdx2 : dihXf x y 2 2 2 z = dihXf x 2 z 2 y 2 := dihXf_base_sym y1 y z
  have hdy1 : dihXf y 2 x 2 z 2 =
      Real.pi / 4 + Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) := by
    have h := dihXf_base_eq a z x ha hzxy (by rw [hD_yxz]; exact hD)
    rw [hD_yxz] at h; rw [h]; exact arctan_mobius_shift (by linarith) (mul_pos ha hzxy)
  have hdy2 : dihXf y z 2 2 2 x = dihXf y 2 x 2 z 2 := dihXf_base_sym a z x
  have hdz1 : dihXf z 2 y 2 x 2 =
      Real.pi / 4 + Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹) := by
    have h := dihXf_base_eq b x y hb hxyz (by rw [hD_zxy]; exact hD)
    rw [hD_zxy] at h; rw [h]; exact arctan_mobius_shift (by linarith) (mul_pos hb hxyz)
  have hdz2 : dihXf z x 2 2 2 y = dihXf z 2 y 2 x 2 := dihXf_base_sym b x y
  have halx : dihXf 2 y z x 2 2 = Real.pi / 2 + (Real.pi / 4 +
      Real.arctan ((y * z - 4 * (y + z - x) - Real.sqrt 8 * s) *
        (y * z - 4 * (y + z - x) + Real.sqrt 8 * s)⁻¹)) := by
    rw [dihXf_lat_eq x y z hD]; congr 1
    rw [show (y * z - 4 * (y + z - x)) * ((Real.sqrt 8)⁻¹ * s⁻¹) =
        (y * z - 4 * (y + z - x)) * (Real.sqrt 8 * s)⁻¹ by rw [mul_inv]]
    exact arctan_mobius_shift halx_pos (mul_pos hs8_pos hs_pos)
  have haly : dihXf 2 z x y 2 2 = Real.pi / 2 +
      Real.arctan ((x * z - 4 * (z + x - y)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) := by
    have h := dihXf_lat_eq y z x (by rw [hD_yxz]; exact hD)
    rw [hD_yxz] at h; rw [mul_comm z x] at h; exact h
  have halz : dihXf 2 x y z 2 2 = Real.pi / 2 +
      Real.arctan ((x * y - 4 * (x + y - z)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) := by
    have h := dihXf_lat_eq z x y (by rw [hD_zxy]; exact hD)
    rw [hD_zxy] at h; exact h
  have hrhs : g3Fun m y1 a b =
      (1 / 12 : ℝ) * s +
      ((-(mm1 / 2) - Real.pi / 500) - (2 * mm1 / Real.pi) *
        (2 * (Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) +
              Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) +
              Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹)) +
         (Real.arctan ((y * z - 4 * (y + z - x) - Real.sqrt 8 * s) *
            (y * z - 4 * (y + z - x) + Real.sqrt 8 * s)⁻¹) +
          Real.arctan ((x * z - 4 * (z + x - y)) * ((Real.sqrt 8)⁻¹ * s⁻¹)) +
          Real.arctan ((x * y - 4 * (x + y - z)) * ((Real.sqrt 8)⁻¹ * s⁻¹))))) +
      ((8 * mm2 / Real.pi) *
        (m * (((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) *
              Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹)) +
         (((63 / 13 : ℝ) - (25 / 13 : ℝ) * a) *
              Real.arctan ((2 * s - a * (z + x - y)) * (2 * s + a * (z + x - y))⁻¹) +
          ((63 / 13 : ℝ) - (25 / 13 : ℝ) * b) *
              Real.arctan ((2 * s - b * (x + y - z)) * (2 * s + b * (x + y - z))⁻¹))) +
       (2 * mm2) * (m * ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y1) +
         (((63 / 13 : ℝ) - (25 / 13 : ℝ) * a) + ((63 / 13 : ℝ) - (25 / 13 : ℝ) * b)))) -
      (1 / 125 : ℝ) * Real.arctan ((2 * s - y1 * (y + z - x)) * (2 * s + y1 * (y + z - x))⁻¹) := by
    unfold g3Fun; dsimp only; rw [← hups_eq]
  rw [hrhs]
  change volX 2 2 2 x y z -
      ((solX y 2 x 2 z 2 + solX z 2 y 2 x 2 + solX x 2 z 2 y 2) * (2 * mm1 / Real.pi) -
        ((lfun (Real.sqrt x * 0.5) * m) * dihXf x 2 z 2 y 2 +
          lfun (Real.sqrt y * 0.5) * dihXf y 2 x 2 z 2 +
          lfun (Real.sqrt z * 0.5) * dihXf z 2 y 2 x 2) * (8 * mm2 / Real.pi)) -
      0.008 * dihXf x y 2 2 2 z = _
  unfold volX solX
  rw [hD_vol, hdx2, hdy2, hdz2, hdx1, hdy1, hdz1, halx, haly, halz,
    lfun_half_sqrt_sq y1 hy1.le, lfun_half_sqrt_sq a ha.le, lfun_half_sqrt_sq b hb.le]
  field_simp [ne_of_gt Real.pi_pos]; ring

private theorem g3_domain_pos (y1 a b : ℝ)
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352)
    (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (heta : ¬ (etaY y1 a b ^ 2 > 1.34 ^ 2)) :
    0 < a * a + b * b - y1 * y1 ∧
    0 < b * b + y1 * y1 - a * a ∧
    0 < y1 * y1 + a * a - b * b ∧
    0 < 2 * upsX (y1 * y1) (a * a) (b * b) - y1 * y1 * (a * a) * (b * b) ∧
    0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) := by
  have hy1_sq_lo : (6.0688 : ℝ) ≤ y1 * y1 := le_trans (by norm_num) (le_mul_self_of_le (by norm_num)
    hy1l)
  have hy1_sq_hi : y1 * y1 ≤ (7.0268 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hy1h) (by
    norm_num)
  have ha_sq_lo : (4 : ℝ) ≤ a * a := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hal)
  have ha_sq_hi : a * a ≤ (6.069 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hah) (by
    norm_num)
  have hb_sq_lo : (4 : ℝ) ≤ b * b := le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hbl)
  have hb_sq_hi : b * b ≤ (6.069 : ℝ) := le_trans (mul_self_le_of_le (by linarith) hbh) (by
    norm_num)
  have hups : 0 < upsX (y1 * y1) (a * a) (b * b) := upsX_pos_slab y1 a b hy1l hy1h hal hah hbl hbh
  have heta_le : etaY y1 a b ^ 2 ≤ (1.34 : ℝ) ^ 2 := le_of_not_gt heta
  rw [etaY_sq_eq_div y1 a b hups, div_le_iff₀ hups] at heta_le
  have halx : 0 < a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) := by
    have hfac : a * a * (b * b) - 4 * (a * a + b * b - y1 * y1) =
        (a * a - 4) * (b * b - 4) + 4 * (y1 * y1 - 4) := by ring
    have hp := mul_nonneg (sub_nonneg.mpr ha_sq_lo) (sub_nonneg.mpr hb_sq_lo)
    rw [hfac]; linarith
  refine ⟨by linarith, by linarith, by linarith, by nlinarith only [heta_le, hy1_sq_hi, ha_sq_hi,
    hb_sq_hi, hups], halx⟩

private theorem four_x1_delta_add_d4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

private theorem dihY_ge_of_not_b234 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hups : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hnb2 : ¬ (delta4Y y1 y2 y3 y4 y5 y6 > 0))
    (hnb3 : ¬ (4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 < 3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))
    (hnb4 : ¬ (4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 > 6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6))
      :
    (1554 / 100000 : ℝ) ≤ 0.008 * dihY y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  have hd4_le : d4 ≤ 0 := le_of_not_gt hnb2
  have hb3' : 3.07 * d4 ^ 2 ≤ 4 * x1 * Δ := by
    have h := le_of_not_gt hnb3; simp only [yOfX, x1DeltaX, delta4SquaredX] at h; linarith
  have hb4' : 4 * x1 * Δ ≤ 6.45 * d4 ^ 2 := by
    have h := le_of_not_gt hnb4; simp only [yOfX, x1DeltaX, delta4SquaredX] at h; linarith
  have hid : 4 * x1 * Δ + d4 ^ 2 = upsX x1 x2 x6 * upsX x1 x3 x5 :=
    four_x1_delta_add_d4_sq x1 x2 x3 x4 x5 x6
  have hd4_ne : d4 ≠ 0 := fun h0 => by rw [h0] at hb4' hid; nlinarith
  have hY_pos : 0 < -d4 := by have : d4 < 0 := lt_of_le_of_ne hd4_le hd4_ne; linarith
  have h4pos : 0 < 4 * x1 * Δ := by nlinarith [sq_pos_of_ne_zero hd4_ne]
  have hX_pos : 0 < Real.sqrt (4 * x1 * Δ) := Real.sqrt_pos.mpr h4pos
  have hdih : dihY y1 y2 y3 y4 y5 y6 = Real.pi / 2 + Real.arctan ((-d4) / Real.sqrt (4 * x1 * Δ)) :=
    by
    unfold dihY dihXf; rw [atn2_eq_arctan hX_pos]
  have hratio : (39 / 100 : ℝ) ≤ (-d4) / Real.sqrt (4 * x1 * Δ) := by
    rw [le_div_iff₀ hX_pos]
    have hsq : (39 / 100 * Real.sqrt (4 * x1 * Δ)) ^ 2 ≤ (-d4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h4pos.le]; nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 39 / 100 by norm_num) hX_pos.le]
  have hatan_mono : Real.arctan (39 / 100 : ℝ) ≤ Real.arctan ((-d4) / Real.sqrt (4 * x1 * Δ)) :=
    Real.arctan_strictMono.monotone hratio
  have hatan_lo : (0.3718 : ℝ) ≤ Real.arctan (39 / 100 : ℝ) := by
    have hp := arctan_ge_poly7 (show (0 : ℝ) ≤ 39 / 100 by norm_num)
    linarith [show (0.3718 : ℝ) ≤ (39 / 100 : ℝ) - (39 / 100) ^ 3 / 3 + (39 / 100) ^ 5 / 5 - (39 /
      100) ^ 7 / 7 by norm_num]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  rw [hdih]; linarith

/-! ## 3. Four 3D Zone Theorems from `FlatCore (flat56)` Certs -/

private theorem gamma3fTarget_eq_g3Fun (m1 : Bool) (cC y1 a b : ℝ)
    (hy1 : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (ha : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352) (hb : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (hcut : if m1 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (heta : ¬ (etaY y1 a b ^ 2 > 1.34 ^ 2)) :
    Kepler.Nli.Engines.RestCompact.gamma3fTarget m1 (1 / 125 : ℝ) cC ![y1, a, 2, 2, 2, b] =
      g3Fun (if m1 then 1 else 0) y1 a b + cC := by
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have h1le : a ≤ 2 * h0 := by linarith
  have h5le : b ≤ 2 * h0 := by linarith
  rw [← Kepler.Nli.Engines.RestCompact.gamma3fExpr_eq_gamma3fTarget m1 (1 / 125 : ℝ) cC ![y1, a, 2,
    2, 2, b]
        (by simpa using hcut) (by simpa using h1le) (by simpa using h5le)]
  have hdom := g3_domain_pos y1 a b hy1 hy1h ha hah hb hbh heta
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlm_eq : ∀ y : ℝ, y ≤ 2 * h0 → lmfun (y / 2) = lfun (y / 2) := fun y hy => by
    unfold lmfun lfun; simp only [show y / 2 ≤ h0 by linarith, ↓reduceIte]
  have hlm0 : lmfun (y1 / 2) = lfun (y1 / 2) * (if m1 then 1 else 0) := by
    cases m1
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero] at hcut ⊢
      unfold lmfun; by_cases hlt : y1 / 2 ≤ h0
      · simp only [hlt, ↓reduceIte]; have heq : y1 / 2 = h0 := by linarith
        rw [heq]; ring
      · simp only [hlt, ↓reduceIte]
    · simp only [↓reduceIte, mul_one] at hcut ⊢; exact hlm_eq y1 hcut
  have hvol : volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 a b =
      volX 2 2 2 (y1 * y1) (a * a) (b * b) := by
    unfold volY volX volXf; rw [hr2]
  have hdih : ∀ a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ,
      a1 = b1 →
      deltaX a1 a2 a3 a4 a5 a6 = deltaX b1 b2 b3 b4 b5 b6 →
      deltaX4 a1 a2 a3 a4 a5 a6 = deltaX4 b1 b2 b3 b4 b5 b6 →
      dihXf a1 a2 a3 a4 a5 a6 = dihXf b1 b2 b3 b4 b5 b6 := by
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 h1 hd hd4
    subst h1; unfold dihXf; rw [hd, hd4]
  have hsol_rot : ∀ p q w : ℝ, solX p q 2 2 2 w = solX q 2 p 2 w 2 := fun p q w => by
    unfold solX; ring
  have hsol_eq : ∀ p q w : ℝ, solY p q (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w =
      solX (q * q) 2 (p * p) 2 (w * w) 2 := fun p q w => by
    unfold solY; simp only [dihY]; rw [hr2]; exact hsol_rot (p * p) (q * q) (w * w)
  have hbase : Kepler.Nli.Engines.RestCompact.gamma3fExpr y1 a b lmfun -
      (1 / 125 : ℝ) * dihY y1 a (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) b =
      g3Fun (if m1 then 1 else 0) y1 a b := by
    unfold Kepler.Nli.Engines.RestCompact.gamma3fExpr
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hvol, hsol_eq y1 a b, hsol_eq a b y1, hsol_eq b y1 a, hlm0, hlm_eq a h1le, hlm_eq b h5le]
    simp only [dihY]; rw [hr2]
    have hsplit := gamma3_sub_dih_eq_g3Fun (if m1 then 1 else 0) y1 a b
      (by linarith) (by linarith) (by linarith) hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1 hdom.2.2.2.2
    rw [← hsplit]
    have hsx : ∀ u : ℝ, 0 ≤ u → Real.sqrt (u * u) = u := fun u hu => Real.sqrt_mul_self hu
    have hsq1 := hsx y1 (by linarith); have hsqa := hsx a (by linarith); have hsqb := hsx b (by
      linarith)
    have h008 : (1 / 125 : ℝ) = 0.008 := by norm_num
    have hd1 := hdih (y1 * y1) (a * a) 2 2 2 (b * b) (y1 * y1) 2 (b * b) 2 (a * a) 2 rfl (by unfold
      deltaX; ring) (by unfold deltaX4; ring)
    have hd2 := hdih (a * a) (b * b) 2 2 2 (y1 * y1) (a * a) 2 (y1 * y1) 2 (b * b) 2 rfl (by unfold
      deltaX; ring) (by unfold deltaX4; ring)
    have hd3 := hdih (b * b) (y1 * y1) 2 2 2 (a * a) (b * b) 2 (a * a) 2 (y1 * y1) 2 rfl (by unfold
      deltaX; ring) (by unfold deltaX4; ring)
    change _ = volX 2 2 2 (y1 * y1) (a * a) (b * b) -
      ((solX (a * a) 2 (y1 * y1) 2 (b * b) 2 + solX (b * b) 2 (a * a) 2 (y1 * y1) 2 + solX (y1 * y1)
        2 (b * b) 2 (a * a) 2) * (2 * mm1 / Real.pi) -
        ((lfun (Real.sqrt (y1 * y1) * 0.5) * (if m1 then 1 else 0)) * dihXf (y1 * y1) 2 (b * b) 2 (a
          * a) 2 +
          lfun (Real.sqrt (a * a) * 0.5) * dihXf (a * a) 2 (y1 * y1) 2 (b * b) 2 +
          lfun (Real.sqrt (b * b) * 0.5) * dihXf (b * b) 2 (a * a) 2 (y1 * y1) 2) * (8 * mm2 /
            Real.pi)) -
      0.008 * dihXf (y1 * y1) (a * a) 2 2 2 (b * b)
    rw [h008, hsq1, hsqa, hsqb,
      show y1 * 0.5 = y1 / 2 by ring, show a * 0.5 = a / 2 by ring, show b * 0.5 = b / 2 by ring,
      hd2, hd3, hd1]
    have hd1' := hdih (y1 * y1) 2 (b * b) 2 (a * a) 2 (y1 * y1) (a * a) 2 2 2 (b * b) rfl (by unfold
      deltaX; ring) (by unfold deltaX4; ring)
    rw [hd1']; ring
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [hbase]

private theorem box_mem_3d {box : CBox6} {y1 a b : ℝ}
    (h0 : (qrToQ (box.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (box.hi 0) : ℝ))
    (h1 : (qrToQ (box.lo 1) : ℝ) ≤ a ∧ a ≤ (qrToQ (box.hi 1) : ℝ))
    (h2 : (qrToQ (box.lo 2) : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ (qrToQ (box.hi 2) : ℝ))
    (h3 : (qrToQ (box.lo 3) : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ (qrToQ (box.hi 3) : ℝ))
    (h4 : (qrToQ (box.lo 4) : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ (qrToQ (box.hi 4) : ℝ))
    (h5 : (qrToQ (box.lo 5) : ℝ) ≤ b ∧ b ≤ (qrToQ (box.hi 5) : ℝ)) :
    (tBox box).mem ![y1, a, 2, 2, 2, b] := by
  intro i; fin_cases i <;> assumption

private theorem eta_of_ixEtaTarget {y1 a b : ℝ}
    (hups : 0 < upsX (y1 * y1) (a * a) (b * b))
    (h : 0 < ixEtaTarget ![y1, a, 2, 2, 2, b]) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 := by
  rw [etaY_sq_eq_div y1 a b hups, gt_iff_lt, div_lt_div_iff₀ (by norm_num) hups]
  unfold ixEtaTarget at h
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have hu : 2 * (y1 * y1 * (a * a) + y1 * y1 * (b * b) + a * a * (b * b)) -
      (y1 * y1 * (y1 * y1) + a * a * (a * a) + b * b * (b * b)) =
      upsX (y1 * y1) (a * a) (b * b) := by unfold upsX; ring
  rw [hu] at h; linarith

private theorem zone_unordered (m : ℝ) (c : ℝ) (y1Lo y1Hi aLo aHi bLo bHi : ℝ)
    (hOrd : ∀ y1 u v : ℝ, y1Lo ≤ y1 → y1 ≤ y1Hi → aLo ≤ u → u ≤ aHi → bLo ≤ v → v ≤ bHi →
      u ≤ v → etaY y1 u v ^ 2 > (4489 : ℝ) / 2500 ∨ c < g3Fun m y1 u v)
    {y1 a b : ℝ}
    (hy1l : y1Lo ≤ y1) (hy1h : y1 ≤ y1Hi)
    (hal : aLo ≤ a) (hah : a ≤ aHi) (hbl : aLo ≤ b) (hbh : b ≤ bHi)
    (hmax : bLo ≤ a ∨ bLo ≤ b) (ha_le_b : aHi ≤ bHi) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ c < g3Fun m y1 a b := by
  by_cases hle : a ≤ b
  · have hvb : bLo ≤ b := by rcases hmax with h | h <;> linarith
    exact hOrd y1 a b hy1l hy1h hal hah hvb hbh hle
  · have hge : b ≤ a := le_of_not_ge hle
    have hva : bLo ≤ a := by rcases hmax with h | h <;> linarith
    have h := hOrd y1 b a hy1l hy1h hbl (le_trans hge hah) hva (le_trans hah ha_le_b) hge
    rw [etaY_symm23 y1 a b, g3Fun_symm m y1 a b]; exact h

private theorem g3_m1_z0 {y1 a b : ℝ}
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.52)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.047) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.047) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (-10 / 10000 : ℝ) < g3Fun 1 y1 a b := by
  refine zone_unordered 1 (-10 / 10000 : ℝ) 2.4635 2.52 2 2.047 2 2.047 ?_ hy1l hy1h hal hah hbl hbh
    (Or.inl hal) le_rfl
  intro y1 u v h1l h1h hul huh hvl hvh hle
  have hups := upsX_pos_slab y1 u v h1l (by linarith) hul (by linarith) hvl (by linarith)
  by_cases heta : etaY y1 u v ^ 2 > (4489 : ℝ) / 2500
  · exact Or.inl heta
  have heta' : ¬ (etaY y1 u v ^ 2 > 1.34 ^ 2) := by rwa [show (1.34 : ℝ) ^ 2 = 4489 / 2500 by
    norm_num]
  have hmem : (tBox box_m1_z0).mem ![y1, u, 2, 2, 2, v] := by
    refine box_mem_3d ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [box_m1_z0, vec6, qrToQ_def]; constructor <;> norm_num <;> linarith)
  rcases zone_disj_m1_z0 ![y1, u, 2, 2, 2, v] hmem hle with hg | he
  · right
    rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨1, 124⟩ : ℝ) = 1 / 125 by change (qrToQ
      ⟨1, 124⟩ : ℝ) = 1 / 125; norm_num [qrToQ_def]] at hg
    rw [gamma3fTarget_eq_g3Fun true _ y1 u v h1l (by linarith) hul (by linarith) hvl (by linarith)
          (by unfold h0; norm_num; linarith) heta'] at hg
    have hc : (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ (⟨(1 : Int), 999⟩ : OxI.QR) : ℝ) = (10 /
      10000 : ℝ) := by change (qrToQ _ : ℝ) = _; norm_num [qrToQ_def]
    simp only [↓reduceIte, hc] at hg; linarith
  · exact Or.inl (eta_of_ixEtaTarget hups he)

private theorem g3_m1_z1 {y1 a b : ℝ}
    (hy1l : (2.4635 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.52)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (hmax : (2.047 : ℝ) ≤ a ∨ (2.047 : ℝ) ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (26 / 10000 : ℝ) < g3Fun 1 y1 a b := by
  refine zone_unordered 1 (26 / 10000 : ℝ) 2.4635 2.52 2 2.46352 2.047 2.46352 ?_ hy1l hy1h hal hah
    hbl hbh hmax le_rfl
  intro y1 u v h1l h1h hul huh hvl hvh hle
  have hups := upsX_pos_slab y1 u v h1l (by linarith) hul huh (by linarith) hvh
  by_cases heta : etaY y1 u v ^ 2 > (4489 : ℝ) / 2500
  · exact Or.inl heta
  have heta' : ¬ (etaY y1 u v ^ 2 > 1.34 ^ 2) := by rwa [show (1.34 : ℝ) ^ 2 = 4489 / 2500 by
    norm_num]
  have hmem : (tBox box_m1_z1).mem ![y1, u, 2, 2, 2, v] := by
    refine box_mem_3d ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [box_m1_z1, vec6, qrToQ_def]; constructor <;> norm_num <;> linarith)
  rcases zone_disj_m1_z1 ![y1, u, 2, 2, 2, v] hmem hle with hg | he
  · right
    rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨1, 124⟩ : ℝ) = 1 / 125 by change (qrToQ
      ⟨1, 124⟩ : ℝ) = 1 / 125; norm_num [qrToQ_def]] at hg
    rw [gamma3fTarget_eq_g3Fun true _ y1 u v h1l (by linarith) hul huh (by linarith) hvh
          (by unfold h0; norm_num; linarith) heta'] at hg
    have hc : (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ (⟨(-13 : Int), 4999⟩ : OxI.QR) : ℝ) = (-26
      / 10000 : ℝ) := by change (qrToQ _ : ℝ) = _; norm_num [qrToQ_def]
    simp only [↓reduceIte, hc] at hg; linarith
  · exact Or.inl (eta_of_ixEtaTarget hups he)

private theorem g3_m0_z0 {y1 a b : ℝ}
    (hy1l : (2.52 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.064) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.064) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (-35 / 10000 : ℝ) < g3Fun 0 y1 a b := by
  refine zone_unordered 0 (-35 / 10000 : ℝ) 2.52 2.6508 2 2.064 2 2.064 ?_ hy1l hy1h hal hah hbl hbh
    (Or.inl hal) le_rfl
  intro y1 u v h1l h1h hul huh hvl hvh hle
  have hups := upsX_pos_slab y1 u v (by linarith) h1h hul (by linarith) hvl (by linarith)
  by_cases heta : etaY y1 u v ^ 2 > (4489 : ℝ) / 2500
  · exact Or.inl heta
  have heta' : ¬ (etaY y1 u v ^ 2 > 1.34 ^ 2) := by rwa [show (1.34 : ℝ) ^ 2 = 4489 / 2500 by
    norm_num]
  have hmem : (tBox box_m0_z0).mem ![y1, u, 2, 2, 2, v] := by
    refine box_mem_3d ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [box_m0_z0, vec6, qrToQ_def]; constructor <;> norm_num <;> linarith)
  rcases zone_disj_m0_z0 ![y1, u, 2, 2, 2, v] hmem hle with hg | he
  · right
    rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨1, 124⟩ : ℝ) = 1 / 125 by change (qrToQ
      ⟨1, 124⟩ : ℝ) = 1 / 125; norm_num [qrToQ_def]] at hg
    rw [gamma3fTarget_eq_g3Fun false _ y1 u v (by linarith) h1h hul (by linarith) hvl (by linarith)
          (by unfold h0; norm_num; linarith) heta'] at hg
    have hc : (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ (⟨(7 : Int), 1999⟩ : OxI.QR) : ℝ) = (35 /
      10000 : ℝ) := by change (qrToQ _ : ℝ) = _; norm_num [qrToQ_def]
    simp only [Bool.false_eq_true, ↓reduceIte, hc] at hg; linarith
  · exact Or.inl (eta_of_ixEtaTarget hups he)

private theorem g3_m0_z1 {y1 a b : ℝ}
    (hy1l : (2.52 : ℝ) ≤ y1) (hy1h : y1 ≤ 2.6508)
    (hal : (2 : ℝ) ≤ a) (hah : a ≤ 2.46352) (hbl : (2 : ℝ) ≤ b) (hbh : b ≤ 2.46352)
    (hmax : (2.064 : ℝ) ≤ a ∨ (2.064 : ℝ) ≤ b) :
    etaY y1 a b ^ 2 > (4489 : ℝ) / 2500 ∨ (51 / 10000 : ℝ) < g3Fun 0 y1 a b := by
  refine zone_unordered 0 (51 / 10000 : ℝ) 2.52 2.6508 2 2.46352 2.064 2.46352 ?_ hy1l hy1h hal hah
    hbl hbh hmax le_rfl
  intro y1 u v h1l h1h hul huh hvl hvh hle
  have hups := upsX_pos_slab y1 u v (by linarith) h1h hul huh (by linarith) hvh
  by_cases heta : etaY y1 u v ^ 2 > (4489 : ℝ) / 2500
  · exact Or.inl heta
  have heta' : ¬ (etaY y1 u v ^ 2 > 1.34 ^ 2) := by rwa [show (1.34 : ℝ) ^ 2 = 4489 / 2500 by
    norm_num]
  have hmem : (tBox box_m0_z1).mem ![y1, u, 2, 2, 2, v] := by
    refine box_mem_3d ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [box_m0_z1, vec6, qrToQ_def]; constructor <;> norm_num <;> linarith)
  rcases zone_disj_m0_z1 ![y1, u, 2, 2, 2, v] hmem hle with hg | he
  · right
    rw [show (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ ⟨1, 124⟩ : ℝ) = 1 / 125 by change (qrToQ
      ⟨1, 124⟩ : ℝ) = 1 / 125; norm_num [qrToQ_def]] at hg
    rw [gamma3fTarget_eq_g3Fun false _ y1 u v (by linarith) h1h hul huh (by linarith) hvh
          (by unfold h0; norm_num; linarith) heta'] at hg
    have hc : (Kepler.Nli.Engines.LpCompact.V2Sound.qrToQ (⟨(-51 : Int), 9999⟩ : OxI.QR) : ℝ) = (-51
      / 10000 : ℝ) := by change (qrToQ _ : ℝ) = _; norm_num [qrToQ_def]
    simp only [Bool.false_eq_true, ↓reduceIte, hc] at hg; linarith
  · exact Or.inl (eta_of_ixEtaTarget hups he)

/-! ## 4. Pure Rational `b3` Corner-Kill & Main Bank Closure -/

private theorem b3_kill_of_corner {x1_lo R2 : ℝ}
    (hx1_lo : 4 ≤ x1_lo) (hR2_hi : R2 ≤ 5)
    (hd_pos : 0 < 16 + x1_lo - 4 * R2) (_hu_pos : 0 < 4 * R2 - x1_lo)
    (hkey : 100 * (4 * R2 - x1_lo) ^ 2 < 407 * (16 + x1_lo - 4 * R2) ^ 2)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hx1 : x1_lo ≤ y1 * y1)
    (_hx2l : 4 ≤ y2 * y2) (hx2h : y2 * y2 ≤ R2) (hx3l : 4 ≤ y3 * y3) (hx3h : y3 * y3 ≤ R2)
    (hx4 : 8 ≤ y4 * y4)
    (_hx5l : 4 ≤ y5 * y5) (hx5h : y5 * y5 ≤ R2) (_hx6l : 4 ≤ y6 * y6) (hx6h : y6 * y6 ≤ R2)
    (_hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 < 3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1_pos : 0 < x1 := by linarith
  set a := R2 - x2; set b := R2 - x6; set c := R2 - x3; set d := R2 - x5
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hba_le : (b - a) * (c - d) ≤ (a + b) * 1 := by
    have hcd_hi : c - d ≤ 1 := by linarith
    have hcd_lo : -1 ≤ c - d := by linarith
    nlinarith only [ha0, hb0, hcd_hi, hcd_lo]
  have hd4_id : -deltaX4 x1 x2 x3 x4 x5 x6 - x1 * (16 + x1_lo - 4 * R2) =
      x1 * (2 * (x4 - 8) + (x1 - x1_lo) + (a + b + c + d)) - (b - a) * (c - d) := by
    dsimp only [a, b, c, d]; unfold deltaX4; ring
  have hd4_lb : x1 * (16 + x1_lo - 4 * R2) ≤ -deltaX4 x1 x2 x3 x4 x5 x6 := by
    nlinarith only [hd4_id, hba_le, hx1_lo, hx1, hx4, ha0, hb0, hc0, hd0]
  have hu1_id : upsX x1 x2 x6 = x1 * (4 * R2 - x1 - 2 * (a + b)) - (x2 - x6) ^ 2 := by
    dsimp only [a, b]; unfold upsX; ring
  have hu2_id : upsX x1 x3 x5 = x1 * (4 * R2 - x1 - 2 * (c + d)) - (x3 - x5) ^ 2 := by
    dsimp only [c, d]; unfold upsX; ring
  have hu1_ub : upsX x1 x2 x6 ≤ x1 * (4 * R2 - x1_lo) := by
    have hpos : 0 ≤ x1 * (x1 - x1_lo + 2 * (a + b)) := mul_nonneg hx1_pos.le (by linarith)
    have hnn := sq_nonneg (x2 - x6)
    nlinarith only [hu1_id, hpos, hnn]
  have hu2_ub : upsX x1 x3 x5 ≤ x1 * (4 * R2 - x1_lo) := by
    have hpos : 0 ≤ x1 * (x1 - x1_lo + 2 * (c + d)) := mul_nonneg hx1_pos.le (by linarith)
    have hnn := sq_nonneg (x3 - x5)
    nlinarith only [hu2_id, hpos, hnn]
  have hU_ub : upsX x1 x2 x6 * upsX x1 x3 x5 ≤ x1 ^ 2 * (4 * R2 - x1_lo) ^ 2 := by
    have hmul := mul_le_mul hu1_ub hu2_ub hups2.le (mul_nonneg hx1_pos.le (by linarith))
    rwa [show x1 * (4 * R2 - x1_lo) * (x1 * (4 * R2 - x1_lo)) = x1 ^ 2 * (4 * R2 - x1_lo) ^ 2 by
      ring] at hmul
  have hd4_sq : x1 ^ 2 * (16 + x1_lo - 4 * R2) ^ 2 ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    have hd_nn : 0 ≤ x1 * (16 + x1_lo - 4 * R2) := mul_nonneg hx1_pos.le hd_pos.le
    have hmul := mul_le_mul hd4_lb hd4_lb hd_nn (le_trans hd_nn hd4_lb)
    rwa [show x1 * (16 + x1_lo - 4 * R2) * (x1 * (16 + x1_lo - 4 * R2)) = x1 ^ 2 * (16 + x1_lo - 4 *
      R2) ^ 2 by ring,
      show (-deltaX4 x1 x2 x3 x4 x5 x6) * (-deltaX4 x1 x2 x3 x4 x5 x6) = deltaX4 x1 x2 x3 x4 x5 x6 ^
        2 by ring] at hmul
  have hstrict : 100 * (upsX x1 x2 x6 * upsX x1 x3 x5) < 407 * deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    have hsq_pos : 0 < x1 ^ 2 := sq_pos_of_pos hx1_pos
    have hmid : 100 * (x1 ^ 2 * (4 * R2 - x1_lo) ^ 2) < 407 * (x1 ^ 2 * (16 + x1_lo - 4 * R2) ^ 2)
      := by
      have h1 := mul_lt_mul_of_pos_left hkey hsq_pos
      linarith [h1]
    linarith [hmid, hU_ub, hd4_sq]
  have hid := four_x1_delta_add_d4_sq x1 x2 x3 x4 x5 x6
  simp only [yOfX, x1DeltaX, delta4SquaredX]; linarith

private theorem b3_kill_m1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (2.4635 : ℝ) ≤ y1) (hy2l : (2 : ℝ) ≤ y2) (hy2h : y2 ≤ 2.047)
    (hy3l : (2 : ℝ) ≤ y3) (hy3h : y3 ≤ 2.047) (hy4 : Real.sqrt 8 ≤ y4)
    (hy5l : (2 : ℝ) ≤ y5) (hy5h : y5 ≤ 2.047) (hy6l : (2 : ℝ) ≤ y6) (hy6h : y6 ≤ 2.047)
    (hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 *
      y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 < 3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  have hx4 : (8 : ℝ) ≤ y4 * y4 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    have hsq := mul_le_mul hy4 hy4 h0 (le_trans h0 hy4)
    rwa [Real.mul_self_sqrt (by norm_num)] at hsq
  exact b3_kill_of_corner (x1_lo := 2.4635 * 2.4635) (R2 := 2.047 * 2.047)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_mul_self_of_le (by norm_num) hy1)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy2l)) (mul_self_le_of_le (by linarith)
      hy2h)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy3l)) (mul_self_le_of_le (by linarith)
      hy3h)
    hx4
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy5l)) (mul_self_le_of_le (by linarith)
      hy5h)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy6l)) (mul_self_le_of_le (by linarith)
      hy6h)
    hups1 hups2

private theorem b3_kill_m0 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (2.52 : ℝ) ≤ y1) (hy2l : (2 : ℝ) ≤ y2) (hy2h : y2 ≤ 2.064)
    (hy3l : (2 : ℝ) ≤ y3) (hy3h : y3 ≤ 2.064) (hy4 : Real.sqrt 8 ≤ y4)
    (hy5l : (2 : ℝ) ≤ y5) (hy5h : y5 ≤ 2.064) (hy6l : (2 : ℝ) ≤ y6) (hy6h : y6 ≤ 2.064)
    (hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) (hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 *
      y5)) :
    4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 < 3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
  have hx4 : (8 : ℝ) ≤ y4 * y4 := by
    have h0 : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    have hsq := mul_le_mul hy4 hy4 h0 (le_trans h0 hy4)
    rwa [Real.mul_self_sqrt (by norm_num)] at hsq
  exact b3_kill_of_corner (x1_lo := 2.52 * 2.52) (R2 := 2.064 * 2.064)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_mul_self_of_le (by norm_num) hy1)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy2l)) (mul_self_le_of_le (by linarith)
      hy2h)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy3l)) (mul_self_le_of_le (by linarith)
      hy3h)
    hx4
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy5l)) (mul_self_le_of_le (by linarith)
      hy5h)
    (le_trans (by norm_num) (le_mul_self_of_le (by norm_num) hy6l)) (mul_self_le_of_le (by linarith)
      hy6h)
    hups1 hups2

private theorem bank_proj_slab (y1 y2 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ 2 * hminus) (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    (2.4635 : ℝ) ≤ y1 ∧ y1 ≤ 2.6508 ∧ (2 : ℝ) ≤ y2 ∧ y2 ≤ 2.46352 ∧ (2 : ℝ) ≤ y6 ∧ y6 ≤ 2.46352 :=
      by
  have hm := nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  refine ⟨?_, ?_, h2, ?_, h6, ?_⟩ <;> linarith

/-- **Complete zero-legacy `FlatCore (flat56)` proof of `bank_IXPOTPA`.** -/
theorem nliRestIXPOTPA : bank_IXPOTPA := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l _h4h h5l h5h h6l h6h
  have hs126 := bank_proj_slab y1 y2 y6 h1l h1h h2l h2h h6l h6h
  have hs135 := bank_proj_slab y1 y3 y5 h1l h1h h3l h3h h5l h5h
  have hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_slab y1 y2 y6 hs126.1 hs126.2.1 hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1
      hs126.2.2.2.2.2
  have hups2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    upsX_pos_slab y1 y3 y5 hs135.1 hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1
      hs135.2.2.2.2.2
  by_cases hb1 : deltaY y1 y2 y3 y4 y5 y6 < 0
  · exact Or.inl hb1
  by_cases hb2 : delta4Y y1 y2 y3 y4 y5 y6 > 0
  · exact Or.inr (Or.inl hb2)
  by_cases hb3 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 < 3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inl hb3))
  by_cases hb4 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 > 6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
  · exact Or.inr (Or.inr (Or.inr (Or.inl hb4)))
  by_cases hb5 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb5))))
  by_cases hb6 : eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb6)))))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
  have he5 : ¬ (etaY y1 y2 y6 ^ 2 > 1.34 ^ 2) := hb5
  have he6 : ¬ (etaY y1 y3 y5 ^ 2 > 1.34 ^ 2) := hb6
  have he5q : ¬ (etaY y1 y2 y6 ^ 2 > (4489 : ℝ) / 2500) := by
    have e : (1.34 : ℝ) ^ 2 = 4489 / 2500 := by norm_num
    rwa [← e]
  have he6q : ¬ (etaY y1 y3 y5 ^ 2 > (4489 : ℝ) / 2500) := by
    have e : (1.34 : ℝ) ^ 2 = 4489 / 2500 := by norm_num
    rwa [← e]
  have hdom1 := g3_domain_pos y1 y2 y6 hs126.1 hs126.2.1 hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1
    hs126.2.2.2.2.2 he5
  have hdom2 := g3_domain_pos y1 y3 y5 hs135.1 hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1
    hs135.2.2.2.2.2 he6
  have hdih := dihY_ge_of_not_b234 y1 y2 y3 y4 y5 y6 (mul_pos hups1 hups2) hb2 hb3 hb4
  have hsplit : yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 =
      g3Fun (h0cut y1) y1 y2 y6 + g3Fun (h0cut y1) y1 y3 y5 + 0.008 * dihY y1 y2 y3 y4 y5 y6 := by
    unfold yOfX dihY
    rw [gamma23Full8X_eq_split,
      gamma3_sub_dih_eq_g3Fun (h0cut y1) y1 y2 y6 (by linarith) (by linarith) (by linarith)
        hdom1.1 hdom1.2.1 hdom1.2.2.1 hdom1.2.2.2.1 hdom1.2.2.2.2,
      gamma3_sub_dih_eq_g3Fun (h0cut y1) y1 y3 y5 (by linarith) (by linarith) (by linarith)
        hdom2.1 hdom2.2.1 hdom2.2.2.1 hdom2.2.2.2.1 hdom2.2.2.2.2]
  rw [hsplit]
  by_cases hcut : y1 ≤ 2.52
  · have hm : h0cut y1 = 1 := by
      unfold h0cut; rw [show h0 = (63 / 50 : ℝ) by unfold h0; norm_num]
      simp only [show y1 ≤ 2 * (63 / 50 : ℝ) by linarith, ↓reduceIte]
    rw [hm]
    by_cases h1in : y2 ≤ 2.047 ∧ y6 ≤ 2.047
    · by_cases h2in : y3 ≤ 2.047 ∧ y5 ≤ 2.047
      · exact absurd (b3_kill_m1 hs126.1 h2l h1in.1 h3l h2in.1 h4l h5l h2in.2 h6l h1in.2 hups1
        hups2) hb3
      · have hg1 := (g3_m1_z0 hs126.1 hcut h2l h1in.1 h6l h1in.2).resolve_left he5q
        have h2out : (2.047 : ℝ) ≤ y3 ∨ (2.047 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.047
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m1_z1 hs135.1 hcut hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2
          h2out).resolve_left he6q
        linarith
    · have h1out : (2.047 : ℝ) ≤ y2 ∨ (2.047 : ℝ) ≤ y6 := by
        by_cases h : y2 ≤ 2.047
        · exact Or.inr (le_of_not_ge (fun h6' => h1in ⟨h, h6'⟩))
        · exact Or.inl (le_of_not_ge h)
      have hg1 := (g3_m1_z1 hs126.1 hcut hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1 hs126.2.2.2.2.2
        h1out).resolve_left he5q
      by_cases h2in : y3 ≤ 2.047 ∧ y5 ≤ 2.047
      · have hg2 := (g3_m1_z0 hs135.1 hcut h3l h2in.1 h5l h2in.2).resolve_left he6q; linarith
      · have h2out : (2.047 : ℝ) ≤ y3 ∨ (2.047 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.047
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m1_z1 hs135.1 hcut hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1 hs135.2.2.2.2.2
          h2out).resolve_left he6q
        linarith
  · have hy1_ge : (2.52 : ℝ) ≤ y1 := le_of_not_ge hcut
    have hm : h0cut y1 = 0 := by
      unfold h0cut; rw [show h0 = (63 / 50 : ℝ) by unfold h0; norm_num]
      simp only [show ¬(y1 ≤ 2 * (63 / 50 : ℝ)) by linarith, ↓reduceIte]
    rw [hm]
    by_cases h1in : y2 ≤ 2.064 ∧ y6 ≤ 2.064
    · by_cases h2in : y3 ≤ 2.064 ∧ y5 ≤ 2.064
      · exact absurd (b3_kill_m0 hy1_ge h2l h1in.1 h3l h2in.1 h4l h5l h2in.2 h6l h1in.2 hups1 hups2)
        hb3
      · have hg1 := (g3_m0_z0 hy1_ge hs126.2.1 h2l h1in.1 h6l h1in.2).resolve_left he5q
        have h2out : (2.064 : ℝ) ≤ y3 ∨ (2.064 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.064
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m0_z1 hy1_ge hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1
          hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith
    · have h1out : (2.064 : ℝ) ≤ y2 ∨ (2.064 : ℝ) ≤ y6 := by
        by_cases h : y2 ≤ 2.064
        · exact Or.inr (le_of_not_ge (fun h6' => h1in ⟨h, h6'⟩))
        · exact Or.inl (le_of_not_ge h)
      have hg1 := (g3_m0_z1 hy1_ge hs126.2.1 hs126.2.2.1 hs126.2.2.2.1 hs126.2.2.2.2.1
        hs126.2.2.2.2.2 h1out).resolve_left he5q
      by_cases h2in : y3 ≤ 2.064 ∧ y5 ≤ 2.064
      · have hg2 := (g3_m0_z0 hy1_ge hs135.2.1 h3l h2in.1 h5l h2in.2).resolve_left he6q; linarith
      · have h2out : (2.064 : ℝ) ≤ y3 ∨ (2.064 : ℝ) ≤ y5 := by
          by_cases h : y3 ≤ 2.064
          · exact Or.inr (le_of_not_ge (fun h5' => h2in ⟨h, h5'⟩))
          · exact Or.inl (le_of_not_ge h)
        have hg2 := (g3_m0_z1 hy1_ge hs135.2.1 hs135.2.2.1 hs135.2.2.2.1 hs135.2.2.2.2.1
          hs135.2.2.2.2.2 h2out).resolve_left he6q
        linarith

end Kepler.Nli.Backport3.IxpotpaFlat56Close
