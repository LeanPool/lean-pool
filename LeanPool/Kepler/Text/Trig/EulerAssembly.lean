/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: EulerDerivCore, EulerAssembly
module

public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import LeanPool.Kepler.Text.Trig.EulerAtn2Kit
public import LeanPool.Kepler.Text.Trig.SphereKit

/-! ### Section: `EulerDerivCore` -/

@[expose] public section

section
namespace Kepler.Text


/-! ## Glue: derivative 0 on a convex interval implies constant -/

/-- HOL `HAS_REAL_DERIVATIVE_ZERO_CONSTANT2` (euler_multivariate.hl:56): a
function with derivative `0` at every point of a convex real interval is
constant on it.  Glue around the one-dimensional mean value theorem
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` with bound `0`. -/
private theorem ea3_const_of_derivWithin_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ y ∈ s, HasDerivWithinAt f 0 s y)
    {x z : ℝ} (hx : x ∈ s) (hz : z ∈ s) : f x = f z := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) hf (fun _ _ => by simp) hx hz
  have h0 : f z - f x = 0 := by simpa using h
  linarith

/-! ## Generic `HasDerivAt` atoms -/

/-- Derivative of an affine function. -/
private theorem ea3_hasDerivAt_lin (m k x : ℝ) :
    HasDerivAt (fun y : ℝ => m * y + k) m x := by
  have h := ((hasDerivAt_id x).const_mul m).add (hasDerivAt_const (c := k) (x := x))
  rwa [show ((m * 1 + 0 : ℝ) = m) from by ring] at h

/-- Derivative of the unit-box quadratic `y ↦ -y² + m·y + k`. -/
private theorem ea3_hasDerivAt_poly (m k x : ℝ) :
    HasDerivAt (fun y : ℝ => -y * y + m * y + k) (-2 * x + m) x := by
  have h1 : HasDerivAt (fun y : ℝ => y * y) (2 * x) x := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_id x).mul (hasDerivAt_id x)) ?_
    simp only [id_eq, mul_one, one_mul]
    ring
  have h3 : HasDerivAt (fun y : ℝ => m * y) m x := by
    have h := (hasDerivAt_id x).const_mul m
    rwa [show ((m * 1 : ℝ) = m) from by ring] at h
  have hAsm := (h1.neg.add h3).add (hasDerivAt_const (c := k) (x := x))
  have h : HasDerivAt (fun y : ℝ => -y * y + m * y + k) ((-2 * x + m) + 0) x := by
    refine hAsm.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards with y
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    · linarith
  rwa [add_zero] at h

/-- Generic derivative of `y ↦ arctan(L(y) / (2 * √(D(y))))` in abstract atoms
(avoids expanding `b, c, x` polynomials inside `field_simp`/`ring`). -/
private theorem ea3_hasDerivAt_arctan_div_two_sqrt {L D : ℝ → ℝ} {L' D' x : ℝ}
    (hL : HasDerivAt L L' x) (hD : HasDerivAt D D' x) (hd : 0 < D x) :
    HasDerivAt (fun y => Real.arctan (L y / (2 * Real.sqrt (D y))))
      ((2 * L' * D x - L x * D') / (Real.sqrt (D x) * (4 * D x + (L x) ^ 2))) x := by
  have hs0 : Real.sqrt (D x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hs20 : (2:ℝ) * Real.sqrt (D x) ≠ 0 := mul_ne_zero two_ne_zero hs0
  have hG := (hD.sqrt (ne_of_gt hd)).const_mul 2
  have hq := (hL.div hG hs20).arctan
  refine hq.congr_deriv ?_
  simp only [Pi.div_apply]
  set s : ℝ := Real.sqrt (D x)
  set l : ℝ := L x
  have hs2 : D x = s ^ 2 := (Real.sq_sqrt hd.le).symm
  rw [hs2]
  have hM : (0:ℝ) < 1 + (l / (2 * s)) ^ 2 := by linarith [sq_nonneg (l / (2 * s))]
  have hE : (0:ℝ) < 4 * s ^ 2 + l ^ 2 := by linarith [sq_nonneg l, sq_pos_of_ne_zero hs0]
  field_simp [hs0, ne_of_gt hM, ne_of_gt hE]
  ring

/-- Generic derivative of `y ↦ arctan(L(y) / √(D(y)))` in abstract atoms. -/
private theorem ea3_hasDerivAt_arctan_div_sqrt {L D : ℝ → ℝ} {L' D' x : ℝ}
    (hL : HasDerivAt L L' x) (hD : HasDerivAt D D' x) (hd : 0 < D x) :
    HasDerivAt (fun y => Real.arctan (L y / Real.sqrt (D y)))
      ((2 * L' * D x - L x * D') / (2 * Real.sqrt (D x) * (D x + (L x) ^ 2))) x := by
  have hs0 : Real.sqrt (D x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hG := hD.sqrt (ne_of_gt hd)
  have hq := (hL.div hG hs0).arctan
  refine hq.congr_deriv ?_
  simp only [Pi.div_apply]
  set s : ℝ := Real.sqrt (D x)
  set l : ℝ := L x
  have hs2 : D x = s ^ 2 := (Real.sq_sqrt hd.le).symm
  rw [hs2]
  have hM : (0:ℝ) < 1 + (l / s) ^ 2 := by linarith [sq_nonneg (l / s)]
  have hE : (0:ℝ) < s ^ 2 + l ^ 2 := by linarith [sq_nonneg l, sq_pos_of_ne_zero hs0]
  field_simp [hs0, ne_of_gt hM, ne_of_gt hE]

/-! ## The unit-box quadratic and the four-slot function -/

/-- The quadratic `a ↦ ups_x a b c - a·b·c` of DERIVATIVE_WRT_A, presented in
polynomial shape (`2·a0 = 2b+2c-bc`, `d(a0) - d(a) = (a - a0)²` etc. all read
off this form). -/
private def ea3_D (b c y : ℝ) : ℝ :=
  -y * y + (2 * b + 2 * c - b * c) * y + (2 * b * c - b * b - c * c)

private theorem ea3_D_eq (b c y : ℝ) :
    ea3_D b c y = upsX y b c - y * b * c := by
  simp only [ea3_D, upsX]
  ring

/-- Derivative of `ea3_D b c` at `x`. -/
private theorem ea3_hD (b c x : ℝ) :
    HasDerivAt (fun y : ℝ => ea3_D b c y) (-2 * x + 2 * b + 2 * c - b * c) x :=
  (ea3_hasDerivAt_poly (2 * b + 2 * c - b * c) (2 * b * c - b * b - c * c) x).congr_of_eventuallyEq
    (by filter_upwards with y; rfl) |>.congr_deriv (by ring)

/-- The FUNCTION of DERIVATIVE_WRT_A (euler_multivariate.hl:372-383): the
whole identity rearranged to `= 0`, as a function of `a` with `b, c` frozen.
The four arctan slots sit over the shared quadratic `ea3_D b c`. -/
private noncomputable def ea3_F (b c : ℝ) : ℝ → ℝ := fun y =>
  -Real.pi / 2
    - Real.arctan ((-2 * y + 2 * b + 2 * c - b * c)
        / (2 * Real.sqrt (ea3_D b c y)))
    - Real.arctan ((-2 * b + 2 * c + 2 * y - c * y)
        / (2 * Real.sqrt (ea3_D b c y)))
    - Real.arctan ((-2 * c + 2 * y + 2 * b - y * b)
        / (2 * Real.sqrt (ea3_D b c y)))
    + 2 * Real.arctan ((8 - y - b - c) / Real.sqrt (ea3_D b c y))

/-! ## Slot derivatives (values reduced at a point with `0 < ea3_D`) -/

/-- Slot 1: `d/dy arctan((-2y+2b+2c-bc)/(2√d))` reduces to `-1/√d` directly
since `L1' = -2` and `L1 = D'`, so `2 * (-2) * d - L1 * L1 = -(4*d + L1^2)`. -/
private theorem ea3_slot1_deriv (b c x : ℝ) (hd : 0 < ea3_D b c x) :
    HasDerivAt (fun y : ℝ => Real.arctan ((-2 * y + 2 * b + 2 * c - b * c)
        / (2 * Real.sqrt (ea3_D b c y))))
      (-1 / Real.sqrt (ea3_D b c x)) x := by
  have hL1 : HasDerivAt (fun y : ℝ => -2 * y + 2 * b + 2 * c - b * c) (-2) x :=
    (ea3_hasDerivAt_lin (-2) (2 * b + 2 * c - b * c) x).congr_of_eventuallyEq
      (by filter_upwards with y; ring)
  refine (ea3_hasDerivAt_arctan_div_two_sqrt hL1 (ea3_hD b c x) hd).congr_deriv ?_
  set s : ℝ := Real.sqrt (ea3_D b c x)
  set d : ℝ := ea3_D b c x
  set l : ℝ := -2 * x + 2 * b + 2 * c - b * c
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hE : 4 * d + l ^ 2 ≠ 0 := ne_of_gt (by linarith [hd, sq_nonneg l])
  field_simp [hs0, hE]
  ring

/-- Slot 2 (`arctan` with numerator `-2b+2c+2y-cy`). -/
private theorem ea3_slot2_deriv (b c x : ℝ) (hd : 0 < ea3_D b c x) :
    HasDerivAt (fun y : ℝ => Real.arctan ((-2 * b + 2 * c + 2 * y - c * y)
        / (2 * Real.sqrt (ea3_D b c y))))
      ((2 * (2 - c) * ea3_D b c x
          - (-2 * b + 2 * c + 2 * x - c * x) * (-2 * x + 2 * b + 2 * c - b * c))
        / (Real.sqrt (ea3_D b c x)
          * (4 * ea3_D b c x + (-2 * b + 2 * c + 2 * x - c * x) ^ 2))) x := by
  have hL2 : HasDerivAt (fun y : ℝ => -2 * b + 2 * c + 2 * y - c * y) (2 - c) x :=
    (ea3_hasDerivAt_lin (2 - c) (2 * c - 2 * b) x).congr_of_eventuallyEq
      (by filter_upwards with y; ring)
  exact ea3_hasDerivAt_arctan_div_two_sqrt hL2 (ea3_hD b c x) hd

/-- Slot 3 (`arctan` with numerator `-2c+2y+2b-yb`). -/
private theorem ea3_slot3_deriv (b c x : ℝ) (hd : 0 < ea3_D b c x) :
    HasDerivAt (fun y : ℝ => Real.arctan ((-2 * c + 2 * y + 2 * b - y * b)
        / (2 * Real.sqrt (ea3_D b c y))))
      ((2 * (2 - b) * ea3_D b c x
          - (-2 * c + 2 * x + 2 * b - x * b) * (-2 * x + 2 * b + 2 * c - b * c))
        / (Real.sqrt (ea3_D b c x)
          * (4 * ea3_D b c x + (-2 * c + 2 * x + 2 * b - x * b) ^ 2))) x := by
  have hL3 : HasDerivAt (fun y : ℝ => -2 * c + 2 * y + 2 * b - y * b) (2 - b) x :=
    (ea3_hasDerivAt_lin (2 - b) (2 * b - 2 * c) x).congr_of_eventuallyEq
      (by filter_upwards with y; ring)
  exact ea3_hasDerivAt_arctan_div_two_sqrt hL3 (ea3_hD b c x) hd

/-- Slot 4 (`arctan((8-y-b-c)/√d)`). -/
private theorem ea3_slot4_deriv (b c x : ℝ) (hd : 0 < ea3_D b c x) :
    HasDerivAt (fun y : ℝ => Real.arctan ((8 - y - b - c)
        / Real.sqrt (ea3_D b c y)))
      ((-2 * ea3_D b c x
          - (8 - x - b - c) * (-2 * x + 2 * b + 2 * c - b * c))
        / (2 * Real.sqrt (ea3_D b c x)
          * (ea3_D b c x + (8 - x - b - c) ^ 2))) x := by
  have hL4 : HasDerivAt (fun y : ℝ => 8 - y - b - c) (-1) x :=
    (ea3_hasDerivAt_lin (-1) (8 - b - c) x).congr_of_eventuallyEq
      (by filter_upwards with y; ring)
  refine (ea3_hasDerivAt_arctan_div_sqrt hL4 (ea3_hD b c x) hd).congr_deriv ?_
  ring

/-- The derivative of `ea3_F b c` vanishes at every point with `0 < ea3_D b c x`:
each denominator and numerator factors cleanly (`E2 = c(4-c)x(4-x)`,
`E3 = b(4-b)x(4-x)`, `G2 = (4-b)(4-c)(4-x)`), reducing the cleared identity to
the degree-2 identity `x(4-x) = (2x-2c+2b-bx) + (2x-2b+2c-cx) - x(x-b-c)`. -/
private theorem ea3_F_deriv (b c x : ℝ) (hd : 0 < ea3_D b c x) :
    HasDerivAt (ea3_F b c) 0 x := by
  have hAsm := ((((hasDerivAt_const (c := -Real.pi / 2) (x := x)).sub
      (ea3_slot1_deriv b c x hd)).sub (ea3_slot2_deriv b c x hd)).sub
      (ea3_slot3_deriv b c x hd)).add ((ea3_slot4_deriv b c x hd).const_mul 2)
  refine hAsm.congr_deriv ?_
  set s : ℝ := Real.sqrt (ea3_D b c x)
  set d : ℝ := ea3_D b c x with hd_def
  set L1 : ℝ := -2 * x + 2 * b + 2 * c - b * c
  set L2 : ℝ := -2 * b + 2 * c + 2 * x - c * x
  set L3 : ℝ := -2 * c + 2 * x + 2 * b - x * b
  set L4 : ℝ := 8 - x - b - c
  set E2 : ℝ := 4 * d + L2 ^ 2
  set E3 : ℝ := 4 * d + L3 ^ 2
  set G2 : ℝ := d + L4 ^ 2
  set N2 : ℝ := 2 * (2 - c) * d - L2 * L1
  set N3 : ℝ := 2 * (2 - b) * d - L3 * L1
  set N4 : ℝ := -2 * d - L4 * L1
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hE2n : E2 ≠ 0 := ne_of_gt (by linarith [hd, sq_nonneg L2])
  have hE3n : E3 ≠ 0 := ne_of_gt (by linarith [hd, sq_nonneg L3])
  have hG2n : G2 ≠ 0 := ne_of_gt (by linarith [hd, sq_nonneg L4])
  -- Six tiny degree-3/4 factorizations (each O(1) proof term!)
  have hE2f : E2 = c * (4 - c) * (x * (4 - x)) := by
    simp only [E2, hd_def, ea3_D, L2]; ring
  have hE3f : E3 = b * (4 - b) * (x * (4 - x)) := by
    simp only [E3, hd_def, ea3_D, L3]; ring
  have hG2f : G2 = (4 - b) * (4 - c) * (4 - x) := by
    simp only [G2, hd_def, ea3_D, L4]; ring
  have hN2f : N2 = c * (4 - c) * (2 * x - 2 * c + 2 * b - b * x) := by
    simp only [N2, hd_def, ea3_D, L1, L2]; ring
  have hN3f : N3 = b * (4 - b) * (2 * x - 2 * b + 2 * c - c * x) := by
    simp only [N3, hd_def, ea3_D, L1, L3]; ring
  have hN4f : N4 = (4 - b) * (4 - c) * (x - b - c) := by
    simp only [N4, hd_def, ea3_D, L1, L4]; ring
  -- Non-zero factors read directly off hE2n, hE3n, hG2n
  have hx4n : x * (4 - x) ≠ 0 := fun h => hE2n (by rw [hE2f, h, mul_zero])
  have h4xn : 4 - x ≠ 0 := fun h => hG2n (by rw [hG2f, h, mul_zero])
  have hc4n : c * (4 - c) ≠ 0 := fun h => hE2n (by rw [hE2f, h, zero_mul])
  have hb4n : b * (4 - b) ≠ 0 := fun h => hE3n (by rw [hE3f, h, zero_mul])
  have h4bc : (4 - b) * (4 - c) ≠ 0 := fun h => hG2n (by rw [hG2f, h, zero_mul])
  have hxne : x ≠ 0 := left_ne_zero_of_mul hx4n
  have hcne : c ≠ 0 := left_ne_zero_of_mul hc4n
  have h4cn : 4 - c ≠ 0 := right_ne_zero_of_mul hc4n
  have hbne : b ≠ 0 := left_ne_zero_of_mul hb4n
  have h4bn : 4 - b ≠ 0 := right_ne_zero_of_mul hb4n
  -- Cancel the common factor in each fraction individually!
  have hr2 : N2 / (s * E2) = (2 * x - 2 * c + 2 * b - b * x) / (s * (x * (4 - x))) := by
    rw [hN2f, hE2f]
    field_simp [hs0, hcne, h4cn, hxne, h4xn]
  have hr3 : N3 / (s * E3) = (2 * x - 2 * b + 2 * c - c * x) / (s * (x * (4 - x))) := by
    rw [hN3f, hE3f]
    field_simp [hs0, hbne, h4bn, hxne, h4xn]
  have hr4 : 2 * (N4 / (2 * s * G2)) = (x - b - c) / (s * (4 - x)) := by
    rw [hN4f, hG2f]
    field_simp [hs0, h4bn, h4cn, h4xn]
  rw [hr2, hr3, hr4]
  field_simp [hs0, hxne, h4xn]
  ring

/-! ## The point value at `a0 = b + c - b·c/2` -/

/-- The branch-safe point-value identity: for `b, c ∈ (0,4)` and
`r² = b(4-b)`, `s² = c(4-c)`, `r, s ≥ 0`,
`π/2 + arctan α + arctan β = 2·arctan γ` where `α = (2-b)s/(2r)`,
`β = (2-c)r/(2s)`, `γ = (4-b)(4-c)/(rs)`.  Using the exact factorization
`(1+α²)(1+β²) = (P·Q/(4rs))²` (`P = 2b+2c-bc > 0`, `Q = 8-P > 0`), the cosine
equality follows directly without degree-16 expansion or branch case-splits;
`Real.strictAntiOn_cos` then closes. -/
private theorem ea3_point_value (b c r s : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hb4 : b < 4) (hc4 : c < 4) (hr : 0 ≤ r) (hsc : 0 ≤ s)
    (hr2 : r ^ 2 = b * (4 - b)) (hs2 : s ^ 2 = c * (4 - c)) :
    Real.pi / 2 + Real.arctan ((2 - b) * s / (2 * r))
        + Real.arctan ((2 - c) * r / (2 * s))
      = 2 * Real.arctan ((4 - b) * (4 - c) / (r * s)) := by
  have hbprod : (0:ℝ) < b * (4 - b) := mul_pos hb (by linarith)
  have hcprod : (0:ℝ) < c * (4 - c) := mul_pos hc (by linarith)
  have hr0 : 0 < r := lt_of_le_of_ne hr (fun h0 => by rw [← h0] at hr2; linarith)
  have hsc0 : 0 < s := lt_of_le_of_ne hsc (fun h0 => by rw [← h0] at hs2; linarith)
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hsne : s ≠ 0 := ne_of_gt hsc0
  set α : ℝ := (2 - b) * s / (2 * r) with hα_def
  set β : ℝ := (2 - c) * r / (2 * s) with hβ_def
  set γ : ℝ := (4 - b) * (4 - c) / (r * s) with hγ_def
  have hγpos : (0:ℝ) < γ :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hr0 hsc0)
  -- Key positive factors `P = 2b+2c-bc` and `Q = 8 - P = 4 + (2-b)(2-c)`
  set P : ℝ := 2 * b + 2 * c - b * c
  set Q : ℝ := 8 - 2 * b - 2 * c + b * c
  have hPpos : 0 < P := by
    have h1 : 0 < b * (4 - c) + c * (4 - b) :=
      add_pos (mul_pos hb (by linarith)) (mul_pos hc (by linarith))
    linarith [show b * (4 - c) + c * (4 - b) = 2 * P from by simp only [P]; ring]
  have hsq1b : (2 - b) ^ 2 < 4 := by
    rw [show (2 - b) ^ 2 = 4 - b * (4 - b) from by ring]; linarith
  have hsq1c : (2 - c) ^ 2 < 4 := by
    rw [show (2 - c) ^ 2 = 4 - c * (4 - c) from by ring]; linarith
  have hablt : (2 - b) * (2 - c) < 4 := by
    linarith [sq_nonneg ((2 - b) - (2 - c))]
  have hQpos : 0 < Q := by
    have h1 : -4 < (2 - b) * (2 - c) := by
      linarith [sq_nonneg ((2 - b) + (2 - c))]
    linarith [show Q = 4 + (2 - b) * (2 - c) from by simp only [Q]; ring]
  have hαβ : α * β = (2 - b) * (2 - c) / 4 := by
    rw [hα_def, hβ_def]; field_simp [hrne, hsne]; ring
  have hαβ1 : α * β < 1 := by linarith
  -- The sum of the two arctans stays inside (-π/2, π/2): its cosine is positive
  have hsumcos : 0 < Real.cos (Real.arctan α + Real.arctan β) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan]
    have hs1 : (0:ℝ) < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by linarith [sq_nonneg α])
    have hsc1 : (0:ℝ) < Real.sqrt (1 + β ^ 2) := Real.sqrt_pos.mpr (by linarith [sq_nonneg β])
    field_simp
    linarith
  have hsumlt : Real.arctan α + Real.arctan β < Real.pi := by
    linarith [Real.arctan_lt_pi_div_two α, Real.arctan_lt_pi_div_two β]
  have hsumgt : -(Real.pi) < Real.arctan α + Real.arctan β := by
    linarith [Real.neg_pi_div_two_lt_arctan α, Real.neg_pi_div_two_lt_arctan β]
  have hmemPi2 : (Real.pi / 2 : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsumub : Real.arctan α + Real.arctan β < Real.pi / 2 := by
    rcases lt_or_ge (Real.arctan α + Real.arctan β) (Real.pi / 2) with h | h
    · exact h
    · exfalso
      have hm1 : (Real.arctan α + Real.arctan β) ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le h with he | hl
      · rw [← he, Real.cos_pi_div_two] at hsumcos; linarith
      · have hanti := Real.strictAntiOn_cos hmemPi2 hm1 hl
        rw [Real.cos_pi_div_two] at hanti; linarith
  have hsumlb : -(Real.pi / 2) < Real.arctan α + Real.arctan β := by
    rcases lt_or_ge (-(Real.pi / 2)) (Real.arctan α + Real.arctan β) with h | h
    · exact h
    · exfalso
      have hw : (-(Real.arctan α + Real.arctan β)) ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le h with he | hl
      · rw [he, Real.cos_neg, Real.cos_pi_div_two] at hsumcos; linarith
      · have hanti := Real.strictAntiOn_cos hmemPi2 hw (by linarith)
        rw [Real.cos_neg, Real.cos_pi_div_two] at hanti; linarith
  have hθ2mem : Real.pi / 2 + Real.arctan α + Real.arctan β ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith, by linarith [hsumub, Real.pi_pos]⟩
  -- Exact tiny factorizations of `1+α²`, `1+β²`, `1-γ²`, `1+γ²`, `α+β`
  have h1α : 1 + α ^ 2 = P * Q / (4 * r ^ 2) := by
    rw [hα_def]; field_simp [hrne]; rw [hr2, hs2]; simp only [P, Q]; ring
  have h1β : 1 + β ^ 2 = P * Q / (4 * s ^ 2) := by
    rw [hβ_def]; field_simp [hsne]; rw [hr2, hs2]; simp only [P, Q]; ring
  have hsqrt_ab : Real.sqrt ((1 + α ^ 2) * (1 + β ^ 2)) = P * Q / (4 * r * s) := by
    have hsq : (1 + α ^ 2) * (1 + β ^ 2) = (P * Q / (4 * r * s)) ^ 2 := by
      rw [h1α, h1β]; ring
    rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg hPpos.le hQpos.le) (by positivity))]
  have h1mγ : 1 - γ ^ 2 = -4 * (4 - b) * (4 - c) * (4 - b - c) / (r ^ 2 * s ^ 2) := by
    rw [hγ_def]; field_simp [hrne, hsne]; rw [hr2, hs2]; ring
  have h1pγ : 1 + γ ^ 2 = 2 * (4 - b) * (4 - c) * Q / (r ^ 2 * s ^ 2) := by
    rw [hγ_def]; field_simp [hrne, hsne]; rw [hr2, hs2]; simp only [Q]; ring
  have hαpβ : α + β = (4 - b - c) * P / (2 * r * s) := by
    rw [hα_def, hβ_def]; field_simp [hrne, hsne]; rw [hr2, hs2]; simp only [P]; ring
  -- Cosines are immediately equal!
  have hBpos : (0:ℝ) < 1 + γ ^ 2 := by linarith [sq_nonneg γ]
  have hDpos : (0:ℝ) < Real.sqrt ((1 + α ^ 2) * (1 + β ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith [sq_nonneg α]) (by linarith [sq_nonneg β]))
  have hcos1 : Real.cos (2 * Real.arctan γ) = (1 - γ ^ 2) / (1 + γ ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by linarith [sq_nonneg γ])]
    field_simp [hBpos.ne']
    ring
  have hcos2 : Real.cos (Real.pi / 2 + Real.arctan α + Real.arctan β)
      = -((α + β) / Real.sqrt ((1 + α ^ 2) * (1 + β ^ 2))) := by
    have hsqmul : Real.sqrt ((1 + α ^ 2) * (1 + β ^ 2))
        = Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + β ^ 2) :=
      Real.sqrt_mul (by linarith [sq_nonneg α]) (1 + β ^ 2)
    rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan,
      Real.cos_arctan, hsqmul]
    field_simp
    ring
  have hcos_eq : Real.cos (2 * Real.arctan γ)
      = Real.cos (Real.pi / 2 + Real.arctan α + Real.arctan β) := by
    rw [hcos1, hcos2, h1mγ, h1pγ, hαpβ, hsqrt_ab]
    have h4bne : (4:ℝ) - b ≠ 0 := by linarith
    have h4cne : (4:ℝ) - c ≠ 0 := by linarith
    field_simp [hrne, hsne, h4bne, h4cne, hPpos.ne', hQpos.ne']
  have hθ1mem : 2 * Real.arctan γ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.arctan_pos.mpr hγpos],
      by linarith [Real.arctan_lt_pi_div_two γ]⟩
  exact (Real.strictAntiOn_cos.injOn hθ1mem hθ2mem hcos_eq).symm

/-! ## The one-variable identity (HOL DERIVATIVE_WRT_C1) -/

/-- Derivative of the C1 combination is identically `0` (chain rule through
`Real.deriv_arctan`; `x ≠ 0` keeps the second argument defined). -/
private theorem ea3_c1_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => -Real.pi / 2 - 2 * Real.arctan (1 - y / 2)
        + 2 * Real.arctan ((4 - y) / y)) 0 x := by
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hg1 : HasDerivAt (fun y : ℝ => 1 - y / 2) ((0:ℝ) - 1 / 2) x :=
    (hasDerivAt_const (c := 1) (x := x)).sub hhalf
  have hA1 := hg1.arctan
  have hsub4 : HasDerivAt (fun y : ℝ => 4 - y) ((0:ℝ) - 1) x :=
    (hasDerivAt_const (c := 4) (x := x)).sub (hasDerivAt_id x)
  have hg2 : HasDerivAt (fun y : ℝ => (4 - y) / y)
      ((((0:ℝ) - 1) * x - (4 - x) * 1) / x ^ 2) x :=
    HasDerivAt.div hsub4 (hasDerivAt_id x) hx
  have hA2 := hg2.arctan
  refine HasDerivAt.congr_deriv
    (((hasDerivAt_const (c := -Real.pi / 2) (x := x)).sub (hA1.const_mul 2)).add
      (hA2.const_mul 2)) ?_
  have hM1 : (0:ℝ) < 1 + (1 - x / 2) ^ 2 := by linarith [sq_nonneg (1 - x / 2)]
  have hM2 : (0:ℝ) < 1 + ((4 - x) / x) ^ 2 := by linarith [sq_nonneg ((4 - x) / x)]
  field_simp [hx, ne_of_gt hM1, ne_of_gt hM2]
  ring

/-- HOL `DERIVATIVE_WRT_C1_Euler_lemma` (euler_multivariate.hl:109).  For any
real interval `P` containing `2` on which `x ≠ 0` and `4 - x ≠ 0`, the
one-variable arctan identity
`-π/2 - 2·arctan(1 - c/2) + 2·arctan((4 - c)/c) = 0` holds. -/
theorem ea3_derivative_wrt_c1 (P : Set ℝ) (hP : Convex ℝ P) (h2 : (2 : ℝ) ∈ P)
    (hne : ∀ x ∈ P, x ≠ 0 ∧ 4 - x ≠ 0) (c : ℝ) (hc : c ∈ P) :
    -Real.pi / 2 - 2 * Real.arctan (1 - c / 2)
        + 2 * Real.arctan ((4 - c) / c) = 0 := by
  have hstep : -Real.pi / 2 - 2 * Real.arctan (1 - c / 2)
      + 2 * Real.arctan ((4 - c) / c)
      = -Real.pi / 2 - 2 * Real.arctan (1 - 2 / 2)
        + 2 * Real.arctan ((4 - 2) / 2) :=
    ea3_const_of_derivWithin_zero hP
      (fun y hy => (ea3_c1_deriv y (hne y hy).1).hasDerivWithinAt) hc h2
  have h2v : -Real.pi / 2 - 2 * Real.arctan (1 - 2 / 2)
      + 2 * Real.arctan ((4 - 2) / 2) = 0 := by
    norm_num [Real.arctan_zero, Real.arctan_one]
    ring
  rw [hstep]
  exact h2v

/-! ## The interval (HOL EULER_TRIANGLE_REAL_INTERVAL) -/

/-- HOL `EULER_TRIANGLE_REAL_INTERVAL` (euler_complement.hl:685): the set of
points `x` with `0 < ups_x x b c - x·b·c` is a real interval, rendered here as
`Convex ℝ`.  (The HOL statement's `a`-premise is not needed for convexity:
concavity of the quadratic gives
`D(px+qy) = p·D x + q·D y + pq(x-y)²`.) -/
theorem ea3_euler_triangle_convex (b c : ℝ) :
    Convex ℝ {x : ℝ | 0 < upsX x b c - x * b * c} := by
  refine convex_iff_add_mem.mpr fun x hx y hy u v hu hv huv => ?_
  by_cases hu0 : u = 0
  · have hv1 : v = 1 := by linarith
    rw [hu0, hv1]
    simpa using hy
  · have hup : (0:ℝ) < u := lt_of_le_of_ne hu (fun hh => hu0 hh.symm)
    have hv1 : v = 1 - u := by linarith
    rw [hv1]
    simp only [smul_eq_mul]
    change 0 < upsX (u * x + (1 - u) * y) b c - (u * x + (1 - u) * y) * b * c
    have hkey : upsX (u * x + (1 - u) * y) b c - (u * x + (1 - u) * y) * b * c
        = u * (upsX x b c - x * b * c) + (1 - u) * (upsX y b c - y * b * c)
          + u * (1 - u) * (x - y) ^ 2 := by
      simp only [upsX]
      ring
    rw [hkey]
    have h1 : (0:ℝ) < u * (upsX x b c - x * b * c) := mul_pos hup hx
    have h2 : (0:ℝ) ≤ (1 - u) * (upsX y b c - y * b * c) :=
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - u) (le_of_lt hy)
    have h3 : (0:ℝ) ≤ u * (1 - u) * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hup) (by linarith : (0:ℝ) ≤ 1 - u))
        (sq_nonneg _)
    linarith

/-! ## The two-variable identity (HOL DERIVATIVE_WRT_A) -/

/-- The value of `ea3_F b c` at the special point `a0 = b + c - b·c/2` is `0`:
there the first arctan argument vanishes (`-2·a0 + 2b + 2c - bc = 0`), and
with `r = √(b(4-b))`, `s = √(c(4-c))`, `√(ea3_D b c a0) = r·s/2`, the
remaining three slots have arguments `α = (2-b)s/(2r)`, `β = (2-c)r/(2s)`,
`γ = (4-b)(4-c)/(rs)`, so `ea3_point_value` applies. -/
private theorem ea3_point_zero (b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hb4 : b < 4)
    (hc4 : c < 4) : ea3_F b c (b + c - b * c / 2) = 0 := by
  have hr : (0:ℝ) ≤ Real.sqrt (b * (4 - b)) := Real.sqrt_nonneg _
  have hsc : (0:ℝ) ≤ Real.sqrt (c * (4 - c)) := Real.sqrt_nonneg _
  have hr0 : 0 < Real.sqrt (b * (4 - b)) :=
    Real.sqrt_pos.mpr (mul_pos hb (by linarith))
  have hsc0 : 0 < Real.sqrt (c * (4 - c)) :=
    Real.sqrt_pos.mpr (mul_pos hc (by linarith))
  have hrne : Real.sqrt (b * (4 - b)) ≠ 0 := ne_of_gt hr0
  have hsne : Real.sqrt (c * (4 - c)) ≠ 0 := ne_of_gt hsc0
  have hr2 : Real.sqrt (b * (4 - b)) ^ 2 = b * (4 - b) :=
    Real.sq_sqrt (mul_nonneg hb.le (by linarith))
  have hs2 : Real.sqrt (c * (4 - c)) ^ 2 = c * (4 - c) :=
    Real.sq_sqrt (mul_nonneg hc.le (by linarith))
  set R : ℝ := Real.sqrt (b * (4 - b))
  set S : ℝ := Real.sqrt (c * (4 - c))
  have hsqrtD : Real.sqrt (ea3_D b c (b + c - b * c / 2)) = R * S / 2 := by
    have hd0sq : ea3_D b c (b + c - b * c / 2) = (R * S / 2) ^ 2 := by
      rw [show (R * S / 2) ^ 2 = R ^ 2 * S ^ 2 / 4 from by ring, hr2, hs2]
      simp only [ea3_D]
      ring
    rw [hd0sq, Real.sqrt_sq (div_nonneg (mul_nonneg hr hsc) (by norm_num))]
  have hL1a0 : -2 * (b + c - b * c / 2) + 2 * b + 2 * c - b * c = 0 := by ring
  have hL2a0 : -2 * b + 2 * c + 2 * (b + c - b * c / 2)
      - c * (b + c - b * c / 2) = c * (2 - b) * (4 - c) / 2 := by ring
  have hL3a0 : -2 * c + 2 * (b + c - b * c / 2) + 2 * b
      - (b + c - b * c / 2) * b = b * (2 - c) * (4 - b) / 2 := by ring
  have hL4a0 : 8 - (b + c - b * c / 2) - b - c = (4 - b) * (4 - c) / 2 := by ring
  have hden : (2:ℝ) * (R * S / 2) = R * S := by ring
  have hα : (c * (2 - b) * (4 - c) / 2) / (R * S) = (2 - b) * S / (2 * R) := by
    field_simp [hrne, hsne]
    rw [show S ^ 2 = c * (4 - c) from hs2]
    ring
  have hβ : (b * (2 - c) * (4 - b) / 2) / (R * S) = (2 - c) * R / (2 * S) := by
    field_simp [hrne, hsne]
    rw [show R ^ 2 = b * (4 - b) from hr2]
    ring
  have hγ : ((4 - b) * (4 - c) / 2) / (R * S / 2) = (4 - b) * (4 - c) / (R * S) := by
    field_simp [hrne, hsne]
  have hident := ea3_point_value b c R S hb hc hb4 hc4 hr hsc hr2 hs2
  simp only [ea3_F]
  rw [hsqrtD, hden, hL2a0, hL3a0, hL4a0, hL1a0]
  simp only [zero_div, Real.arctan_zero, hα, hβ, hγ]
  linarith

/-- DERIVATIVE_WRT_A core (euler_multivariate.hl:372-383): `ea3_F b c` is
identically `0` on the convex set `{y | 0 < ups_x y b c - y·b·c}` — it has
vanishing derivative there (`ea3_F_deriv`) and vanishes at the special point
`a0 = b + c - b·c/2`, which lies in the set because
`ea3_D b c a0 = ea3_D b c a + (a - a0)²`. -/
private theorem ea3_core (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hb4 : b < 4)
    (hc4 : c < 4) (hda : 0 < upsX a b c - a * b * c) : ea3_F b c a = 0 := by
  have hconv : Convex ℝ {y : ℝ | 0 < upsX y b c - y * b * c} :=
    ea3_euler_triangle_convex b c
  have hFS : ∀ y ∈ {y : ℝ | 0 < upsX y b c - y * b * c},
      HasDerivWithinAt (ea3_F b c) 0 {y : ℝ | 0 < upsX y b c - y * b * c} y := by
    intro y hy
    exact (ea3_F_deriv b c y (by rw [ea3_D_eq]; exact hy)).hasDerivWithinAt
  have hdd : ea3_D b c (b + c - b * c / 2)
      = ea3_D b c a + (a - (b + c - b * c / 2)) ^ 2 := by
    simp only [ea3_D]
    ring
  have hdaD : 0 < ea3_D b c a := by
    rw [ea3_D_eq]; exact hda
  have ha0mem : 0 < upsX (b + c - b * c / 2) b c
      - (b + c - b * c / 2) * b * c := by
    rw [← ea3_D_eq, hdd]
    linarith [sq_nonneg (a - (b + c - b * c / 2)), hdaD]
  have hEq : ea3_F b c a = ea3_F b c (b + c - b * c / 2) :=
    ea3_const_of_derivWithin_zero hconv hFS hda ha0mem
  rw [hEq, ea3_point_zero b c hb hc hb4 hc4]

/-- HOL `DERIVATIVE_WRT_A_Euler_lemma` (euler_multivariate.hl:351), stated
premise-for-premise.  With `d = ups_x a b c - a·b·c > 0`, `0 < a, b, c < 4`:

`π/2 - atn((-2a+2b+2c-bc)/(2√d)) + π/2 - atn((-2b+2c+2a-ca)/(2√d))
+ π/2 - atn((-2c+2a+2b-ab)/(2√d)) - π = π - 2·atn((8-a-b-c)/√d)`.

(The premises `0 < a` and `a < 4` are HOL-faithful but not consumed by the
proof — the identity only needs `b, c ∈ (0, 4)` and `0 < d`.) -/
theorem ea3_derivative_wrt_a (a b c : ℝ)
    (hd : 0 < upsX a b c - a * b * c)
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c) (hlt : a < 4 ∧ b < 4 ∧ c < 4) :
    Real.pi / 2
        - Real.arctan ((-2 * a + 2 * b + 2 * c - b * c)
          / (2 * Real.sqrt (upsX a b c - a * b * c)))
      + Real.pi / 2
        - Real.arctan ((-2 * b + 2 * c + 2 * a - c * a)
          / (2 * Real.sqrt (upsX a b c - a * b * c)))
      + Real.pi / 2
        - Real.arctan ((-2 * c + 2 * a + 2 * b - a * b)
          / (2 * Real.sqrt (upsX a b c - a * b * c)))
      - Real.pi
      = Real.pi - 2 * Real.arctan ((8 - a - b - c)
        / Real.sqrt (upsX a b c - a * b * c)) := by
  have h := ea3_core a b c hpos.2.1 hpos.2.2 hlt.2.1 hlt.2.2 hd
  simp only [ea3_F] at h
  rw [ea3_D_eq] at h
  linarith

end Kepler.Text
end

/-! ### Section: `EulerAssembly` -/
noncomputable section
open Kepler.Geom


namespace Kepler.Text

/-! ## §0 Atoms: distances, dots, collinearity permutations, ups bounds -/

private theorem ea4_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

private theorem ea4_coe_sub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = ((a : V3) : Fin 3 → ℝ) - ((b : V3) : Fin 3 → ℝ) := rfl

private theorem ea4_dist_sq (x y : V3) :
    dist x y ^ 2 = ((y - x : V3) : Fin 3 → ℝ) ⬝ᵥ ((y - x : V3) : Fin 3 → ℝ) := by
  have h : dist x y ^ 2 = ((y - x : V3)) ⬝ᵥ ((y - x : V3)) := by
    rw [dist_eq_norm, show (x : V3) - y = -((y : V3) - x) from by abel, norm_neg,
      norm_sq_eq_dot]
  rw [h]

private theorem ea4_dmix (f g : Fin 3 → ℝ) :
    (f - g) ⬝ᵥ (f - g) = f ⬝ᵥ f + g ⬝ᵥ g - 2 * (f ⬝ᵥ g) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f g]
  ring

/-- The law of cosines at the dot level (Collect_geom `DIST_POW2_DOT`). -/
private theorem ea4_law_cos (a b c : V3) :
    dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2
      = 2 * (((b - a : V3) : Fin 3 → ℝ) ⬝ᵥ ((c - a : V3) : Fin 3 → ℝ)) := by
  rw [ea4_dist_sq a b, ea4_dist_sq a c, ea4_dist_sq b c]
  have hcb : ((c - b : V3) : Fin 3 → ℝ)
      = ((c - a : V3) : Fin 3 → ℝ) - ((b - a : V3) : Fin 3 → ℝ) := by
    rw [show (c : V3) - b = (c - a : V3) - (b - a : V3) from by abel, ea4_coe_sub]
  rw [hcb, ea4_dmix,
    dotProduct_comm (((c - a : V3) : Fin 3 → ℝ)) (((b - a : V3) : Fin 3 → ℝ))]
  ring

/-- `ups_x` is symmetric in its first two arguments (Collect_geom `UPS_X_SYM`). -/
private theorem ea4_upsX_sym (a b c : ℝ) : upsX a b c = upsX b a c := by
  simp only [upsX]; ring

/-- Three-point collinearity is invariant under swapping the last two points. -/
private theorem ea4_collinear3_right (a b c : V3) :
    Collinear3 a b c ↔ Collinear3 a c b := by
  have key : ∀ p q r : V3, Collinear3 p q r → Collinear3 p r q := by
    intro p q r hcol
    refine hcol.subset ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  unfold Collinear3
  exact ⟨fun h => key a b c h, fun h => key a c b h⟩

/-- Gram form of the ups bound at a unit leading edge: `ups_x 1 1 x = x(4-x)`. -/
private theorem ea4_ups4_unit (x : ℝ) : upsX (1:ℝ) 1 x = x * (4 - x) := by
  simp only [upsX]; ring

/-- From `0 < ups_x 1 1 x` read off `0 < x < 4` (both factors of `x(4-x)`). -/
private theorem ea4_unit_lt4 {x : ℝ} (h : 0 < upsX (1 : ℝ) 1 x) : 0 < x ∧ x < 4 := by
  rw [ea4_ups4_unit x] at h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exfalso
    have t : x * (4 - x) ≤ 0 := by
      calc x * (4 - x) = -((-x) * (4 - x)) := by ring
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
    linarith
  · exfalso
    have h0 : x * (4 - x) = 0 := by rw [hx]; norm_num
    linarith
  · rcases lt_trichotomy x 4 with hx2 | hx2 | hx2
    · exact ⟨hx, hx2⟩
    · exfalso
      have h0 : x * (4 - x) = 0 := by rw [hx2]; norm_num
      linarith
    · exfalso
      have t : x * (4 - x) ≤ 0 := by
        calc x * (4 - x) = -((x - 4) * x) := by ring
          _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
      linarith

/-- The key 6-premise fact (closes the W1 recorded merge gap): positive `ups_x`
with a positive first entry forces the other two entries positive, since
`ups_x a b c = 4ac - (b-a-c)^2` bounds `b > (sqrt a - sqrt c)^2 >= 0`. -/
private theorem ea4_pos_of_upsX_pos {a b c : ℝ} (ha : 0 < a) (h : 0 < upsX a b c) :
    0 < b ∧ 0 < c := by
  have hkey : upsX a b c = 4 * a * c - (b - a - c) ^ 2 := by
    simp only [upsX]; ring
  rw [hkey] at h
  have hge : (0:ℝ) ≤ (b - a - c) ^ 2 := sq_nonneg _
  have hac : (0:ℝ) < 4 * a * c := by linarith
  have h4c : (0:ℝ) < 4 * c := by
    have hEq : a * (4 * c) = 4 * a * c := by ring
    have h0 : a * 0 < a * (4 * c) := by rw [mul_zero, hEq]; exact hac
    exact lt_of_mul_lt_mul_left h0 ha.le
  have hc : (0:ℝ) < c := by
    have hd4 : (0:ℝ) < 4 := by norm_num
    have h5 : c = 4 * c / 4 := by field_simp
    rw [h5]; exact div_pos h4c hd4
  have hsm : Real.sqrt (a * c) = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha.le c
  have hsqrtac : (2 * Real.sqrt (a * c)) ^ 2 = 4 * a * c := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hc.le)]
    ring
  have hlt : (b - a - c) ^ 2 < (2 * Real.sqrt (a * c)) ^ 2 := by
    rw [hsqrtac]; linarith
  have habs : |b - a - c| < 2 * Real.sqrt (a * c) := by
    have hh := sq_lt_sq.mp hlt
    rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.sqrt (a * c))] at hh
  obtain ⟨hlo, -⟩ := abs_lt.mp habs
  have hbound : (Real.sqrt a - Real.sqrt c) ^ 2 = a + c - 2 * Real.sqrt (a * c) := by
    have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    linear_combination (norm := ring_nf) hsa + hsc + 2 * hsm
  have hb : (0:ℝ) < b := by
    linarith [hlo, hbound, sq_nonneg (Real.sqrt a - Real.sqrt c)]
  exact ⟨hb, hc⟩

/-- First quadrant: on `0 < a` the value is `arctan (b / a)` (verbatim copy of
the W1 private atom, which is not exported). -/
private theorem ea4_atn2_xpos (a b : ℝ) (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]
    ring
  · have hz : 0 < -(b / a) := by
      rw [neg_pos]
      exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]
    ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1
    simp at h1
    linarith

/-- `atn2` is positively homogeneous in both arguments (the scaling step of
HOL `EULER_FORMULA_RESCALE`: `sqrt d = m*n*p * sqrt d'`, `2*p = m*n*p * 2*p'`). -/
theorem ea4_atn2_smul {c a b : ℝ} (hc : 0 < c) :
    atn2 (c * a) (c * b) = atn2 a b := by
  have hcb : |c * b| = c * |b| := by rw [abs_mul, abs_of_pos hc]
  have hcond : |c * b| < c * a ↔ |b| < a := by
    rw [hcb]
    constructor
    · intro hh; exact lt_of_mul_lt_mul_left hh hc.le
    · intro hh; exact mul_lt_mul_of_pos_left hh hc
  have hcbne : b ≠ 0 → (c * b : ℝ) ≠ 0 := fun hh => mul_ne_zero (ne_of_gt hc) hh
  unfold atn2
  rcases lt_or_ge (abs b) a with h1 | h1
  · simp only [hcond.mpr h1, h1, ↓reduceIte]
    rw [show (c * b) / (c * a) = b / a from by field_simp]
  · have h1c : ¬ |c * b| < c * a :=
      not_lt.mpr (by rw [hcb]; exact mul_le_mul_of_nonneg_left h1 hc.le)
    simp only [h1c, not_lt.mpr h1, ↓reduceIte]
    rcases lt_trichotomy b 0 with h2 | h2 | h2
    · have hcbneg : c * b < 0 := by
        have ht := mul_lt_mul_of_pos_left h2 hc
        rwa [mul_zero] at ht
      simp only [show ¬ (0:ℝ) < c * b by linarith, show ¬ (0:ℝ) < b by linarith,
        hcbneg, h2, ↓reduceIte]
      rw [show (c * a) / (c * b) = a / b from by field_simp [hcbne (ne_of_lt h2)]]
    · subst h2
      norm_num
    · simp only [mul_pos hc h2, h2, ↓reduceIte]
      rw [show (c * a) / (c * b) = a / b from by field_simp [hcbne (ne_of_gt h2)]]

/-! ## §1 `euler_p` and the translation to `eulerA_x` -/

/-- HOL `euler_p` (sphere.hl:394, via `ylist` sphere.hl:387): the functional
`y1*y2*y3 + y1*(w2 dot w3) + y2*(w1 dot w3) + y3*(w1 dot w2)` with
`y_i = dist v0 v_i`, `w_i = v_i - v0` (the two inner slots are stated in the
`w1 dot w3` orientation that the law of cosines produces; mathematically the
HOL `w3 dot w1` / `w2 dot w1` by dot symmetry). -/
noncomputable def ea4_eulerP (v0 v1 v2 v3 : V3) : ℝ :=
  dist v0 v1 * dist v0 v2 * dist v0 v3
    + dist v0 v1 * (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
    + dist v0 v2 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
    + dist v0 v3 * (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))

/-- The merge_ineq.hl:899-916 translation (HOL `euler_p_eulerA_x`): `euler_p`
is `eulerA_x` at the squared edge lengths (the law of cosines turns each
`x2 + x3 - x4` into `2 * w dot w`; `sqrt (dist^2) = dist`).  This is the
by-product consumed by LocalAuto22:161 once that lane's `euler_p` stub gains
its body (same shape as `euler_p_eulerA_x_p22` there). -/
theorem ea4_euler_p_eulerAX (v0 v1 v2 v3 : V3) :
    ea4_eulerP v0 v1 v2 v3 =
      ea1_eulerAX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  unfold ea4_eulerP ea1_eulerAX
  have hs1 : Real.sqrt (dist v0 v1 ^ 2) = dist v0 v1 := Real.sqrt_sq dist_nonneg
  have hs2 : Real.sqrt (dist v0 v2 ^ 2) = dist v0 v2 := Real.sqrt_sq dist_nonneg
  have hs3 : Real.sqrt (dist v0 v3 ^ 2) = dist v0 v3 := Real.sqrt_sq dist_nonneg
  rw [hs1, hs2, hs3, ea4_law_cos v0 v2 v3, ea4_law_cos v0 v1 v3, ea4_law_cos v0 v1 v2]
  ring

/-- The rescale algebra (`LEMMA_FOR_EULER_AFTER_RESCALE`, euler_complement.hl):
under a positive rescaling of the three edges out of `v0`, `euler_p` scales by
exactly `m * n * p` — every term carries one factor of each edge. -/
theorem ea4_euler_after_rescale (v0 v1 v2 v3 u0 u1 u2 u3 : V3) (m n p : ℝ)
    (hm1 : v1 - v0 = m • (u1 - u0)) (hm2 : v2 - v0 = n • (u2 - u0))
    (hm3 : v3 - v0 = p • (u3 - u0)) (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    ea4_eulerP v0 v1 v2 v3 = (m * n * p) * ea4_eulerP u0 u1 u2 u3 := by
  have e1 : dist v0 v1 = m * dist u0 u1 := by
    rw [dist_eq_norm, show (v0 : V3) - v1 = -((v1 : V3) - v0) from by abel, norm_neg, hm1,
      norm_smul, Real.norm_eq_abs, abs_of_pos hm, ← dist_eq_norm, dist_comm u1 u0]
  have e2 : dist v0 v2 = n * dist u0 u2 := by
    rw [dist_eq_norm, show (v0 : V3) - v2 = -((v2 : V3) - v0) from by abel, norm_neg, hm2,
      norm_smul, Real.norm_eq_abs, abs_of_pos hn, ← dist_eq_norm, dist_comm u2 u0]
  have e3 : dist v0 v3 = p * dist u0 u3 := by
    rw [dist_eq_norm, show (v0 : V3) - v3 = -((v3 : V3) - v0) from by abel, norm_neg, hm3,
      norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← dist_eq_norm, dist_comm u3 u0]
  have f1 : (((v2 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = (n * p) * (((u2 - u0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((u3 - u0 : V3) : Fin 3 → ℝ)) := by
    rw [hm2, hm3, ea4_coe_smul, ea4_coe_smul, dotProduct_smul, smul_dotProduct]
    ring
  have f2 : (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v3 - v0 : V3) : Fin 3 → ℝ))
      = (m * p) * (((u1 - u0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((u3 - u0 : V3) : Fin 3 → ℝ)) := by
    rw [hm1, hm3, ea4_coe_smul, ea4_coe_smul, dotProduct_smul, smul_dotProduct]
    ring
  have f3 : (((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v2 - v0 : V3) : Fin 3 → ℝ))
      = (m * n) * (((u1 - u0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((u2 - u0 : V3) : Fin 3 → ℝ)) := by
    rw [hm1, hm2, ea4_coe_smul, ea4_coe_smul, dotProduct_smul, smul_dotProduct]
    ring
  unfold ea4_eulerP
  rw [e1, e2, e3, f1, f2, f3]
  ring

/-! ## §2 The unit box: EULER_ANGLE_SUM_rescal -/

/-- HOL `EULER_ANGLE_SUM_rescal` (euler_main_theorem.hl:42-59): the Euler
angle sum for a tetrahedron whose three edges out of `v0` have unit length,
i.e. the `x1 = x2 = x3 = 1` box.  Noncollinearity comes from `0 < delta_x`
(W2 `ea2_not_collinear_of_delta_pos`), the three angles collapse to
`pi/2 - atn(L_i / (2 sqrt d))` with `L_i = -2x+2y+2z-yz` the rotated
`delta_x4` at the unit box, and the identity closes with W3
`ea3_derivative_wrt_a` at `(x4, x5, x6)`. -/
theorem ea4_euler_angle_sum_rescal (v0 v1 v2 v3 : V3) (x4 x5 x6 : ℝ)
    (e4 : dist v2 v3 ^ 2 = x4) (e5 : dist v1 v3 ^ 2 = x5) (e6 : dist v1 v2 ^ 2 = x6)
    (h1 : dist v0 v1 = 1) (h2 : dist v0 v2 = 1) (h3 : dist v0 v3 = 1)
    (hd : 0 < deltaX (1 : ℝ) 1 1 x4 x5 x6) :
    dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - Real.pi
      = Real.pi - 2 * atn2 (Real.sqrt (deltaX (1:ℝ) 1 1 x4 x5 x6))
          (2 * ea4_eulerP v0 v1 v2 v3) := by
  -- the Gram core of the unit box
  have hDkey : deltaX (1:ℝ) 1 1 x4 x5 x6 = upsX x4 x5 x6 - x4 * x5 * x6 := by
    simp only [deltaX, upsX]; ring
  -- noncollinearity from `0 < d` (HOL DELTA_X_LT_0_COLLINEAR)
  have hdD : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
      (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
    rw [h1, h2, h3, e4, e5, e6]; simp only [one_pow]; exact hd
  have hnc := ea2_not_collinear_of_delta_pos v0 v1 v2 v3 hdD
  -- the ups bounds at the unit box, each from a noncollinear triple
  have hu_x6 : 0 < upsX (1:ℝ) 1 x6 := by
    have ht := (ea2_upsX_pos_iff v0 v1 v2).mpr hnc.1
    rwa [h1, h2, one_pow, e6] at ht
  have hu_x5 : 0 < upsX (1:ℝ) 1 x5 := by
    have ht := (ea2_upsX_pos_iff v0 v1 v3).mpr hnc.2.1
    rwa [h1, h3, one_pow, e5] at ht
  have hu_x4 : 0 < upsX (1:ℝ) 1 x4 := by
    have ht := (ea2_upsX_pos_iff v0 v3 v2).mpr hnc.2.2
    rwa [h3, h2, one_pow, dist_comm v3 v2, e4] at ht
  have hp4 := ea4_unit_lt4 hu_x4
  have hp5 := ea4_unit_lt4 hu_x5
  have hp6 := ea4_unit_lt4 hu_x6
  -- the six ups premises for the dihV -> dihXf bridges (three rotations)
  have hb1 : 0 < upsX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v1 v2 ^ 2) :=
    (ea2_upsX_pos_iff v0 v1 v2).mpr hnc.1
  have hb2 : 0 < upsX (dist v0 v1 ^ 2) (dist v0 v3 ^ 2) (dist v1 v3 ^ 2) :=
    (ea2_upsX_pos_iff v0 v1 v3).mpr hnc.2.1
  have hb3 : 0 < upsX (dist v0 v2 ^ 2) (dist v0 v3 ^ 2) (dist v2 v3 ^ 2) := by
    have ht := (ea2_upsX_pos_iff v0 v3 v2).mpr hnc.2.2
    rwa [ea4_upsX_sym, dist_comm v3 v2] at ht
  have hb4 : 0 < upsX (dist v0 v2 ^ 2) (dist v0 v1 ^ 2) (dist v2 v1 ^ 2) :=
    (ea2_upsX_pos_iff v0 v2 v1).mpr
      (fun hcol => hnc.1 ((ea4_collinear3_right v0 v1 v2).mpr hcol))
  have hb5 : 0 < upsX (dist v0 v3 ^ 2) (dist v0 v1 ^ 2) (dist v3 v1 ^ 2) :=
    (ea2_upsX_pos_iff v0 v3 v1).mpr
      (fun hcol => hnc.2.1 ((ea4_collinear3_right v0 v1 v3).mpr hcol))
  have hb6 : 0 < upsX (dist v0 v3 ^ 2) (dist v0 v2 ^ 2) (dist v3 v2 ^ 2) :=
    (ea2_upsX_pos_iff v0 v3 v2).mpr hnc.2.2
  -- shared numeric atoms
  set D : ℝ := deltaX (1:ℝ) 1 1 x4 x5 x6 with hDdef
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hd
  have h2sD : 0 < 2 * Real.sqrt D := by linarith
  have hsq4 : Real.sqrt (4 * D) = 2 * Real.sqrt D := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have d4unit : deltaX4 (1:ℝ) 1 1 x4 x5 x6 = -2 * x4 + 2 * x5 + 2 * x6 - x5 * x6 := by
    simp only [deltaX4]; ring
  -- the distance-form rewrite atoms for the three rotated dihXf tuples
  have hDsym : ∀ a b c : ℝ, deltaX (1:ℝ) 1 1 a b c = deltaX (1:ℝ) 1 1 c a b := by
    intro a b c
    simp only [deltaX]
    ring
  have hDf1 : deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
      (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) = D := by
    rw [h1, h2, h3, e4, e5, e6]; simp only [one_pow]; exact hDdef.symm
  have hD4f1 : deltaX4 (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
      (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)
      = deltaX4 (1:ℝ) 1 1 x4 x5 x6 := by
    rw [h1, h2, h3, e4, e5, e6]; simp only [one_pow]
  have hDf2 : deltaX (dist v0 v2 ^ 2) (dist v0 v3 ^ 2) (dist v0 v1 ^ 2)
      (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) (dist v2 v3 ^ 2) = D := by
    rw [h2, h3, h1]; simp only [one_pow]
    rw [dist_comm v3 v1, e5, dist_comm v2 v1, e6, e4, hDsym x5 x6 x4]
  have hD4f2 : deltaX4 (dist v0 v2 ^ 2) (dist v0 v3 ^ 2) (dist v0 v1 ^ 2)
      (dist v3 v1 ^ 2) (dist v2 v1 ^ 2) (dist v2 v3 ^ 2)
      = deltaX4 (1:ℝ) 1 1 x5 x6 x4 := by
    rw [h2, h3, h1]; simp only [one_pow]
    rw [dist_comm v3 v1, e5, dist_comm v2 v1, e6, e4]
  have hDf3 : deltaX (dist v0 v3 ^ 2) (dist v0 v1 ^ 2) (dist v0 v2 ^ 2)
      (dist v1 v2 ^ 2) (dist v3 v2 ^ 2) (dist v3 v1 ^ 2) = D := by
    rw [h3, h1, h2]; simp only [one_pow]
    rw [dist_comm v3 v2, e4, dist_comm v3 v1, e5, e6, ← hDsym x4 x5 x6]
  have hD4f3 : deltaX4 (dist v0 v3 ^ 2) (dist v0 v1 ^ 2) (dist v0 v2 ^ 2)
      (dist v1 v2 ^ 2) (dist v3 v2 ^ 2) (dist v3 v1 ^ 2)
      = deltaX4 (1:ℝ) 1 1 x6 x4 x5 := by
    rw [h3, h1, h2]; simp only [one_pow]
    rw [dist_comm v3 v2, e4, dist_comm v3 v1, e5, e6]
  -- the three angles collapse to the three ea3 slots
  have halpha1 : dihV v0 v1 v2 v3
      = Real.pi / 2 - Real.arctan ((-2 * x4 + 2 * x5 + 2 * x6 - x5 * x6) / (2 * Real.sqrt D)) := by
    rw [ea2_dihV_dih_x v0 v1 v2 v3 hb1 hb2, dihXf, hDf1, hD4f1,
      show (4:ℝ) * dist v0 v1 ^ 2 = 4 from by rw [h1]; norm_num,
      d4unit, hsq4, ea1_atn2_rneg _ _ (Or.inr h2sD), ea4_atn2_xpos _ _ h2sD]
    ring
  have halpha2 : dihV v0 v2 v3 v1
      = Real.pi / 2 - Real.arctan ((-2 * x5 + 2 * x6 + 2 * x4 - x6 * x4) / (2 * Real.sqrt D)) := by
    rw [ea2_dihV_dih_x v0 v2 v3 v1 hb3 hb4, dihXf, hDf2, hD4f2,
      show (4:ℝ) * dist v0 v2 ^ 2 = 4 from by rw [h2]; norm_num,
      show deltaX4 (1:ℝ) 1 1 x5 x6 x4 = -2 * x5 + 2 * x6 + 2 * x4 - x6 * x4 from by
        simp only [deltaX4]; ring,
      hsq4, ea1_atn2_rneg _ _ (Or.inr h2sD), ea4_atn2_xpos _ _ h2sD]
    ring
  have halpha3 : dihV v0 v3 v1 v2
      = Real.pi / 2 - Real.arctan ((-2 * x6 + 2 * x4 + 2 * x5 - x4 * x5) / (2 * Real.sqrt D)) := by
    rw [ea2_dihV_dih_x v0 v3 v1 v2 hb5 hb6, dihXf, hDf3, hD4f3,
      show (4:ℝ) * dist v0 v3 ^ 2 = 4 from by rw [h3]; norm_num,
      show deltaX4 (1:ℝ) 1 1 x6 x4 x5 = -2 * x6 + 2 * x4 + 2 * x5 - x4 * x5 from by
        simp only [deltaX4]; ring,
      hsq4, ea1_atn2_rneg _ _ (Or.inr h2sD), ea4_atn2_xpos _ _ h2sD]
    ring
  -- euler_p at the unit box = 4 - (x4+x5+x6)/2, so 2p = 8 - x4 - x5 - x6
  have hpE : 2 * ea4_eulerP v0 v1 v2 v3 = 8 - x4 - x5 - x6 := by
    have htr := ea4_euler_p_eulerAX v0 v1 v2 v3
    rw [htr, h1, h2, h3, e4, e5, e6]
    simp only [one_pow, ea1_eulerAX, Real.sqrt_one]
    linarith
  -- the W3 identity at (x4, x5, x6), restated in D
  have hsum := ea3_derivative_wrt_a x4 x5 x6 (by rw [← hDkey]; exact hd)
    ⟨hp4.1, hp5.1, hp6.1⟩ ⟨hp4.2, hp5.2, hp6.2⟩
  rw [← hDkey] at hsum
  -- assembly
  rw [halpha1, halpha2, halpha3, hpE,
    ea4_atn2_xpos (Real.sqrt D) (8 - x4 - x5 - x6) hsD]
  linarith [hsum]

/-! ## §3 EULER_TRIANGLE (unit box -> all shapes) -/

/-- HOL `EULER_TRIANGLE` (euler_main_theorem.hl:504-518, i.e. the
`EULER_FORMULA_RESCALE` direction realized): for any tetrahedron with
`0 < delta_x`, the three solid-angle angles satisfy
`alpha1 + alpha2 + alpha3 - pi = pi - 2 * atn2 (sqrt d) (2 * euler_p)`. -/
theorem ea4_euler_triangle (v0 v1 v2 v3 : V3)
    (hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)) :
    dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - Real.pi
      = Real.pi - 2 * atn2 (Real.sqrt (deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2)
          (dist v0 v3 ^ 2) (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)))
          (2 * ea4_eulerP v0 v1 v2 v3) := by
  -- Step 1: the three edges out of v0 are nondegenerate (else d = 0)
  have hd1 : 0 < dist v0 v1 := by
    by_contra hcon
    have hz : dist v0 v1 = 0 := le_antisymm (le_of_not_gt hcon) dist_nonneg
    have hv1 : v0 = v1 := dist_eq_zero.mp hz
    subst hv1
    rw [dist_self, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hd
    have h0 : deltaX 0 (dist v0 v2 ^ 2) (dist v0 v3 ^ 2) (dist v2 v3 ^ 2)
        (dist v0 v3 ^ 2) (dist v0 v2 ^ 2) = 0 := by unfold deltaX; ring
    rw [h0] at hd
    linarith
  have hd2 : 0 < dist v0 v2 := by
    by_contra hcon
    have hz : dist v0 v2 = 0 := le_antisymm (le_of_not_gt hcon) dist_nonneg
    have hv2 : v0 = v2 := dist_eq_zero.mp hz
    subst hv2
    rw [dist_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), dist_comm v1 v0] at hd
    have h0 : deltaX (dist v0 v1 ^ 2) 0 (dist v0 v3 ^ 2) (dist v0 v3 ^ 2)
        (dist v1 v3 ^ 2) (dist v0 v1 ^ 2) = 0 := by unfold deltaX; ring
    rw [h0] at hd
    linarith
  have hd3 : 0 < dist v0 v3 := by
    by_contra hcon
    have hz : dist v0 v3 = 0 := le_antisymm (le_of_not_gt hcon) dist_nonneg
    have hv3 : v0 = v3 := dist_eq_zero.mp hz
    subst hv3
    rw [dist_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), dist_comm v2 v0, dist_comm v1 v0] at hd
    have h0 : deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) 0 (dist v0 v2 ^ 2)
        (dist v0 v1 ^ 2) (dist v1 v2 ^ 2) = 0 := by unfold deltaX; ring
    rw [h0] at hd
    linarith
  -- Step 2: rescale each edge to unit length about v0
  set u1 : V3 := v0 + (dist v0 v1)⁻¹ • (v1 - v0 : V3) with hu1def
  set u2 : V3 := v0 + (dist v0 v2)⁻¹ • (v2 - v0 : V3) with hu2def
  set u3 : V3 := v0 + (dist v0 v3)⁻¹ • (v3 - v0 : V3) with hu3def
  have hdu1 : (u1 - v0 : V3) = (dist v0 v1)⁻¹ • (v1 - v0 : V3) := by
    rw [hu1def]; abel
  have hdu2 : (u2 - v0 : V3) = (dist v0 v2)⁻¹ • (v2 - v0 : V3) := by
    rw [hu2def]; abel
  have hdu3 : (u3 - v0 : V3) = (dist v0 v3)⁻¹ • (v3 - v0 : V3) := by
    rw [hu3def]; abel
  have hD1 : (v1 - v0 : V3) = dist v0 v1 • (u1 - v0 : V3) := by
    rw [hdu1, smul_smul, mul_inv_cancel₀ (ne_of_gt hd1), one_smul]
  have hD2 : (v2 - v0 : V3) = dist v0 v2 • (u2 - v0 : V3) := by
    rw [hdu2, smul_smul, mul_inv_cancel₀ (ne_of_gt hd2), one_smul]
  have hD3 : (v3 - v0 : V3) = dist v0 v3 • (u3 - v0 : V3) := by
    rw [hdu3, smul_smul, mul_inv_cancel₀ (ne_of_gt hd3), one_smul]
  -- Step 3: dihV is rescale-invariant
  have halpha1 : dihV v0 v1 v2 v3 = dihV v0 u1 u2 u3 :=
    ea2_dihv_rescale_unchanged v0 v1 v2 v3 v0 u1 u2 u3 (dist v0 v1) (dist v0 v2)
      (dist v0 v3) hD1 hD2 hD3 hd1 hd2 hd3
  have halpha2 : dihV v0 v2 v3 v1 = dihV v0 u2 u3 u1 :=
    ea2_dihv_rescale_unchanged v0 v2 v3 v1 v0 u2 u3 u1 (dist v0 v2) (dist v0 v3)
      (dist v0 v1) hD2 hD3 hD1 hd2 hd3 hd1
  have halpha3 : dihV v0 v3 v1 v2 = dihV v0 u3 u1 u2 :=
    ea2_dihv_rescale_unchanged v0 v3 v1 v2 v0 u3 u1 u2 (dist v0 v3) (dist v0 v1)
      (dist v0 v2) hD3 hD1 hD2 hd3 hd1 hd2
  -- Step 4: sqrt delta_x rescales by m*n*p
  have hmnp : 0 < dist v0 v1 * dist v0 v2 * dist v0 v3 :=
    mul_pos (mul_pos hd1 hd2) hd3
  have hsqrt : Real.sqrt (deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2))
      = (dist v0 v1 * dist v0 v2 * dist v0 v3) * Real.sqrt (deltaX (dist v0 u1 ^ 2)
        (dist v0 u2 ^ 2) (dist v0 u3 ^ 2) (dist u2 u3 ^ 2) (dist u1 u3 ^ 2)
        (dist u1 u2 ^ 2)) :=
    ea2_sqrt_delta_rescale v0 v1 v2 v3 v0 u1 u2 u3 (dist v0 v1) (dist v0 v2)
      (dist v0 v3) hD1 hD2 hD3 hd1.le hd2.le hd3.le
  have hS : 0 < Real.sqrt (deltaX (dist v0 u1 ^ 2) (dist v0 u2 ^ 2) (dist v0 u3 ^ 2)
      (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2)) := by
    by_contra hle
    have hzero : Real.sqrt (deltaX (dist v0 u1 ^ 2) (dist v0 u2 ^ 2) (dist v0 u3 ^ 2)
        (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2)) = 0 :=
      le_antisymm (le_of_not_gt hle) (Real.sqrt_nonneg _)
    rw [hzero] at hsqrt
    have hpos : 0 < Real.sqrt (deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2)) := Real.sqrt_pos.mpr hd
    linarith
  have hd' : 0 < deltaX (dist v0 u1 ^ 2) (dist v0 u2 ^ 2) (dist v0 u3 ^ 2)
      (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) := by
    by_contra hle
    have hzero : Real.sqrt (deltaX (dist v0 u1 ^ 2) (dist v0 u2 ^ 2) (dist v0 u3 ^ 2)
        (dist u2 u3 ^ 2) (dist u1 u3 ^ 2) (dist u1 u2 ^ 2)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hle)
    rw [hzero] at hS
    linarith
  -- Step 5: unit distances
  have hu1d : dist v0 u1 = 1 := by
    rw [dist_eq_norm, show (v0 : V3) - u1 = -((u1 : V3) - v0) from by abel, norm_neg,
      hdu1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd1), ← dist_eq_norm,
      dist_comm v1 v0, inv_mul_cancel₀ (ne_of_gt hd1)]
  have hu2d : dist v0 u2 = 1 := by
    rw [dist_eq_norm, show (v0 : V3) - u2 = -((u2 : V3) - v0) from by abel, norm_neg,
      hdu2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd2), ← dist_eq_norm,
      dist_comm v2 v0, inv_mul_cancel₀ (ne_of_gt hd2)]
  have hu3d : dist v0 u3 = 1 := by
    rw [dist_eq_norm, show (v0 : V3) - u3 = -((u3 : V3) - v0) from by abel, norm_neg,
      hdu3, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd3), ← dist_eq_norm,
      dist_comm v3 v0, inv_mul_cancel₀ (ne_of_gt hd3)]
  -- Step 6: the unit case, then rescale the atn2 arguments back
  have hdD' : 0 < deltaX (1:ℝ) 1 1 (dist u2 u3 ^ 2) (dist u1 u3 ^ 2)
      (dist u1 u2 ^ 2) := by
    have hc := hd'
    rw [show dist v0 u1 ^ 2 = (1:ℝ) from by rw [hu1d]; norm_num,
      show dist v0 u2 ^ 2 = (1:ℝ) from by rw [hu2d]; norm_num,
      show dist v0 u3 ^ 2 = (1:ℝ) from by rw [hu3d]; norm_num] at hc
    exact hc
  have hunit := ea4_euler_angle_sum_rescal v0 u1 u2 u3 (dist u2 u3 ^ 2)
    (dist u1 u3 ^ 2) (dist u1 u2 ^ 2) rfl rfl rfl hu1d hu2d hu3d hdD'
  have hp2 : 2 * ea4_eulerP v0 v1 v2 v3
      = (dist v0 v1 * dist v0 v2 * dist v0 v3)
        * (2 * ea4_eulerP v0 u1 u2 u3) := by
    rw [ea4_euler_after_rescale v0 v1 v2 v3 v0 u1 u2 u3 (dist v0 v1) (dist v0 v2)
      (dist v0 v3) hD1 hD2 hD3 hd1 hd2 hd3]
    ring
  rw [halpha1, halpha2, halpha3, hsqrt, hp2, hu1d, hu2d, hu3d]
  simp only [one_pow]
  rw [ea4_atn2_smul hmnp]
  exact hunit

/-! ## §4 Assembly: sol_x = sol_euler_x and the 6-premise anchor -/

/-- HOL `sol_x_sol_euler_x` (merge_ineq.hl:841-916), premise-for-premise with
`sol_euler_x` inlined as `2 * atn2 (2 * eulerA_x) (sqrt delta_x)`
(sphere.hl:735): at a proper tetrahedron the dihXf solid angle equals the
euler arctangent form.  The witness simplex comes from W2
`ea2_simplex_exists`, the three angles from `ea4_euler_triangle`, and the
`pi/2` swap from W1 `ea1_pi2_sub_atn2`. -/
theorem ea4_sol_x_sol_euler_x (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 < x1) (u1 : 0 < upsX x1 x2 x6) (u2 : 0 < upsX x2 x3 x4)
    (u3 : 0 < upsX x1 x3 x5) (he : 0 < ea1_eulerAX x1 x2 x3 x4 x5 x6)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    solX x1 x2 x3 x4 x5 x6 =
      2 * atn2 (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
        (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)) := by
  obtain ⟨v0, v1, v2, v3, e01, e02, e03, e23, e13, e12, -, -, -, -⟩ :=
    ea2_simplex_exists x1 x2 x3 x4 x5 x6 h1 u1 hd
  -- the three dihV bridges, at the three rotations
  have c1 : dihV v0 v1 v2 v3 = dihXf x1 x2 x3 x4 x5 x6 := by
    rw [ea2_dihV_dih_x v0 v1 v2 v3 (by rw [e01, e02, e12]; exact u1)
        (by rw [e01, e03, e13]; exact u3),
      e01, e02, e03, e23, e13, e12]
  have c2 : dihV v0 v2 v3 v1 = dihXf x2 x3 x1 x5 x6 x4 := by
    have hu := ea2_dihV_dih_x v0 v2 v3 v1
      (by rw [e02, e03, e23]; exact u2)
      (by rw [e02, e01, show dist v2 v1 ^ 2 = x6 from by rw [dist_comm v2 v1]; exact e12];
          rw [ea4_upsX_sym]; exact u1)
    rw [hu, e02, e03, e01, show dist v3 v1 ^ 2 = x5 from by rw [dist_comm v3 v1]; exact e13,
      show dist v2 v1 ^ 2 = x6 from by rw [dist_comm v2 v1]; exact e12, e23]
  have c3 : dihV v0 v3 v1 v2 = dihXf x3 x1 x2 x6 x4 x5 := by
    have hu := ea2_dihV_dih_x v0 v3 v1 v2
      (by rw [e03, e01, show dist v3 v1 ^ 2 = x5 from by rw [dist_comm v3 v1]; exact e13];
          rw [ea4_upsX_sym]; exact u3)
      (by rw [e03, e02, show dist v3 v2 ^ 2 = x4 from by rw [dist_comm v3 v2]; exact e23];
          rw [ea4_upsX_sym]; exact u2)
    rw [hu, e03, e01, e02, e12,
      show dist v3 v2 ^ 2 = x4 from by rw [dist_comm v3 v2]; exact e23,
      show dist v3 v1 ^ 2 = x5 from by rw [dist_comm v3 v1]; exact e13]
  -- the angle-sum identity at the witness simplex
  have hdD : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
      (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
    rw [e01, e02, e03, e23, e13, e12]; exact hd
  -- the pi/2 swap (merge_ineq.hl:893-897, pi2_sub_atn2)
  have hswap : Real.pi - 2 * atn2 (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6))
        (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
      = 2 * atn2 (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
        (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)) := by
    have hkey := ea1_pi2_sub_atn2 (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
      (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)) (by linarith) (Real.sqrt_pos.mpr hd)
    calc Real.pi - 2 * atn2 (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6))
          (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
        = Real.pi - 2 * (Real.pi / 2 - atn2 (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
            (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6))) := by rw [← hkey]
      _ = 2 * atn2 (2 * ea1_eulerAX x1 x2 x3 x4 x5 x6)
            (Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)) := by ring
  unfold solX
  rw [← c1, ← c2, ← c3, ea4_euler_triangle v0 v1 v2 v3 hdD,
    e01, e02, e03, e23, e13, e12, ea4_euler_p_eulerAX v0 v1 v2 v3,
    e01, e02, e03, e23, e13, e12, hswap]

/-- The 6-premise anchor `ea1_euler_anchor6` (verbatim mirror of PA21
`p21k_euler_anchor`): the strengthened merge of merge_ineq.hl:841
`sol_x_sol_euler_x` (six premises, proved above) with merge:1060
`sol_x_sol_x_sqrtdelta` (W1 `ea1_sol_euler_x_sqrtdelta`).  The W1-recorded
premise gap closes here: `0 < x2` and `0 < x3` follow from the six premises
via `ea4_pos_of_upsX_pos` (`4*x1*x6 > (x2-x1-x6)^2` bounds
`x2 > (sqrt x1 - sqrt x6)^2 >= 0`).  W5 wiring: one `exact` after
`ea1_eulerAX = eulerAX` (`rfl`, identical bodies). -/
theorem ea4_euler_anchor6 : ea1_euler_anchor6 := by
  intro x1 x2 x3 x4 x5 x6 h1 u1 u2 u3 he hd
  obtain ⟨h2, -⟩ := ea4_pos_of_upsX_pos h1 u1
  obtain ⟨h3, -⟩ := ea4_pos_of_upsX_pos h2 u2
  rw [ea4_sol_x_sol_euler_x x1 x2 x3 x4 x5 x6 h1 u1 u2 u3 he hd,
    ea1_sol_euler_x_sqrtdelta x1 x2 x3 x4 x5 x6 h1 h2 h3 he hd.le]

end Kepler.Text
end
