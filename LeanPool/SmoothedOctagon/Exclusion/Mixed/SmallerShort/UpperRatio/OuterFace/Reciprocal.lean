/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Defs
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.Polynomials
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.FirstTest
public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.UpperRatio.OuterFace.Reciprocal.SecondTest

/-!
# Smaller-short window, upper ratio: reciprocal-shape convexity of the outer tests

On the rectangle `13/6 ≤ x ≤ 12/5`, `5/8 ≤ c ≤ 7/8`, `1/x ≤ r ≤ 5/6`, `3/4 ≤ u ≤ 4/5`, both
outer tests satisfy `(H_j)_rr > 1/2`. For `H₀`: the third derivative is positive by the
coefficient bounds `ur_comp`, `ur_Wb`, and `(H₀)_rr(1/x) > 1/2` by the identities A. For `H₁`:
the residue `L = e⁴R` (`R = W(ξ)/7 - 17/4`, `ξ = -d/e`) is positive by the identities B,
`Z⁴(H₁)_rrr` increases and is positive at `r = 1/x` by D, and `(H₁)_rr(1/x) > 1/2` by C. The
identities A-D write the relevant cleared quantity, which is affine in `u`, as the combination
`(16 - 20u)P_{·,0} + (20u - 15)P_{·,1}` (up to constant factors) of the eight bivariate
polynomials `P_{A,0}`, …, `P_{D,1}` of `Reciprocal/Polynomials`, each positive on the box.

## Main API

* `ur_comp`, `ur_Wb`: bounds on the components and on the quartic coefficients of `W`.
* `ur_H0d2_gt`, `ur_H1d2_gt`: `(H_j)_rr > 1/2` on the rectangle.
* `ur_H0_le_max`, `ur_H1_le_max`: each test is at most the larger endpoint value on any
  subinterval of `[1/x, 5/6]`.
-/

@[expose] public section

namespace SmoothedOctagon

open Real Set

/-! ### Convexity -/

/-- `(H₁)_rrr > 0` (identities D). -/
theorem ur_H1d3_pos {x c u r : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (hr : 1 / x ≤ r) (_hr2 : r ≤ 5 / 6) :
    0 < urH1d3 x c u r := by
  obtain ⟨he, he', -⟩ := ur_comp hx hx2 hc hc2 hu hu2
  obtain ⟨-, -, hW3, hW4⟩ := ur_Wb hx hx2 hc hc2 hu hu2
  obtain ⟨hr5, hZ2, hZb, -, hZZ⟩ := ur_Zb hx hx2 hc hc2 hr
  have he0 : 0 < x - c := by linarith
  have hZ0 : 0 < urZr x c r := by linarith
  have hS : 0 < 1 + x := by linarith
  have keyD : 324 * (1 + x) * (urW4 x c u * (7 / 3) ^ 4 - 7 * urLr x c u -
      3 * (x - c) / 14 * (7 / 3) ^ 4) = (16 - 20 * u) * urPD0 (x - 2) (c - 5 / 8) / 4096 +
      (20 * u - 15) * urPD1 (x - 2) (c - 5 / 8) / 20480 := by
    unfold urLr urRr urXi urWr urW4 urDr urd1 urd2 urJ2 ssE0 urPD0 urPD1
    field_simp
    ring
  have hD0 := ur_PD0_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hD1 := ur_PD1_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hD : 0 < urW4 x c u * (7 / 3) ^ 4 - 7 * urLr x c u - 3 * (x - c) / 14 * (7 / 3) ^ 4 := by
    have : 0 < 324 * (1 + x) * (urW4 x c u * (7 / 3) ^ 4 - 7 * urLr x c u -
        3 * (x - c) / 14 * (7 / 3) ^ 4) := by
      rw [keyD]; exact ur_affine_pos hu hu2 hD0 hD1 (by norm_num) (by norm_num)
    exact pos_of_mul_pos_right this (by positivity)
  -- `A(r) ≥ 6W₄/(7e) - 9/49 > 0`
  have hA : 6 * urW4 x c u / (7 * (x - c)) - 9 / 49 ≤
      3 * urW3 x c u / 98 + 6 * urW4 x c u * r / 49 + 6 * urW4 x c u / (7 * (x - c)) := by
    have : 0 ≤ 6 * urW4 x c u * r / 49 := by
      have : 0 ≤ r := by linarith
      positivity
    linarith
  have hA0 : 0 < 6 * urW4 x c u / (7 * (x - c)) - 9 / 49 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith
  have hZ4 : (7 / 3) ^ 4 ≤ urZr x c r ^ 4 := pow_le_pow_left₀ (by norm_num) (hZb.trans hZZ) 4
  have hg : 0 < (3 * urW3 x c u / 98 + 6 * urW4 x c u * r / 49 +
      6 * urW4 x c u / (7 * (x - c))) * urZr x c r ^ 4 - 6 * (x - c) ^ 3 * urRr x c u +
      2 * (x - c) ^ 3 * urZr x c r := by
    have h1 := mul_le_mul hA hZ4 (by positivity) (hA0.le.trans hA)
    have e : (6 * urW4 x c u / (7 * (x - c)) - 9 / 49) * (7 / 3) ^ 4 -
        6 * (x - c) ^ 3 * urRr x c u = 6 / (7 * (x - c)) * (urW4 x c u * (7 / 3) ^ 4 -
        7 * urLr x c u - 3 * (x - c) / 14 * (7 / 3) ^ 4) := by
      unfold urLr; field_simp; ring
    have h2 : 0 < 6 / (7 * (x - c)) * (urW4 x c u * (7 / 3) ^ 4 - 7 * urLr x c u -
        3 * (x - c) / 14 * (7 / 3) ^ 4) := mul_pos (by positivity) hD
    have h3 : 0 < 2 * (x - c) ^ 3 * urZr x c r := by positivity
    linarith
  rw [ur_H1d3_eq he0.ne' hZ0.ne']
  have e : 3 * urW3 x c u / 98 + 6 * urW4 x c u * r / 49 + 6 * urW4 x c u / (7 * (x - c)) -
      6 * (x - c) ^ 3 * urRr x c u / urZr x c r ^ 4 + 2 * (x - c) ^ 3 / urZr x c r ^ 3 =
      ((3 * urW3 x c u / 98 + 6 * urW4 x c u * r / 49 + 6 * urW4 x c u / (7 * (x - c))) *
        urZr x c r ^ 4 - 6 * (x - c) ^ 3 * urRr x c u + 2 * (x - c) ^ 3 * urZr x c r) /
        urZr x c r ^ 4 := by
    field_simp
  rw [e]
  positivity

/-- The identity C for `107520e²S𝒞`. -/
theorem ur_keyC {x c u : ℝ} (hx0 : x ≠ 0) (he0 : x - c ≠ 0) (hS : 1 + x ≠ 0) :
    107520 * (x - c) ^ 2 * (1 + x) * (-urELd2 x c u - 2 / 3 +
      6 * urW4 x c u / (7 * (x - c) * x) + 2 * urW3 x c u / (7 * (x - c)) -
      2 * (1 + c) * urW4 x c u / (7 * (x - c) ^ 2) + 27 * urLr x c u / (256 * (x - c) ^ 2) -
      3 / 5 - 1 / 2) = (16 - 20 * u) * urPC0 (x - 2) (c - 5 / 8) / 4096 +
      (20 * u - 15) * urPC1 (x - 2) (c - 5 / 8) / 4096 := by
    unfold urELd2 urLr urRr urXi urWr urW3 urW4 urDr urd1 urd2 urJ2 ssE0 urPC0 urPC1
    field_simp
    ring

/-- `(H₁)_rr(1/x) > 1/2` (identities C). -/
theorem ur_H1d2_edge {x c u : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) :
    1 / 2 < urH1d2 x c u (1 / x) := by
  obtain ⟨he, he', -⟩ := ur_comp hx hx2 hc hc2 hu hu2
  obtain ⟨hW2, -, hW3, hW4⟩ := ur_Wb hx hx2 hc hc2 hu hu2
  obtain ⟨hr5, -, hZb, hZb', -⟩ := ur_Zb hx hx2 hc hc2 le_rfl
  have hx0 : 0 < x := by linarith
  have he0 : 0 < x - c := by linarith
  have hS : 0 < 1 + x := by linarith
  have hL := ur_L_pos hx hx2 hc hc2 hu hu2
  have keyC := ur_keyC (x := x) (c := c) (u := u) hx0.ne' he0.ne' hS.ne'
  have hC0 := ur_PC0_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hC1 := ur_PC1_pos (h := x - 2) (t := c - 5 / 8) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hC : 0 < -urELd2 x c u - 2 / 3 + 6 * urW4 x c u / (7 * (x - c) * x) +
      2 * urW3 x c u / (7 * (x - c)) - 2 * (1 + c) * urW4 x c u / (7 * (x - c) ^ 2) +
      27 * urLr x c u / (256 * (x - c) ^ 2) - 3 / 5 - 1 / 2 := by
    have : 0 < 107520 * (x - c) ^ 2 * (1 + x) * (-urELd2 x c u - 2 / 3 +
        6 * urW4 x c u / (7 * (x - c) * x) + 2 * urW3 x c u / (7 * (x - c)) -
        2 * (1 + c) * urW4 x c u / (7 * (x - c) ^ 2) + 27 * urLr x c u / (256 * (x - c) ^ 2) -
        3 / 5 - 1 / 2) := by
      rw [keyC]; exact ur_affine_pos hu hu2 hC0 hC1 (by norm_num) (by norm_num)
    exact pos_of_mul_pos_right this (by positivity)
  -- the three comparisons in the divided form
  have hWd2 : -(2 / 3) < urWd2 x c u (1 / x) / 196 := by
    unfold urWd2
    have h6 : 1 / x ≤ 6 / 13 := by rw [div_le_iff₀ hx0]; linarith
    have h1 : -6 * (6 / 13) ≤ urW3 x c u * (1 / x) := by
      rcases le_total 0 (urW3 x c u) with h | h
      · have : 0 ≤ urW3 x c u * (1 / x) := by positivity
        linarith
      · nlinarith
    have h2 : 0 ≤ urW4 x c u * (1 / x) ^ 2 := by
      have : 0 ≤ urW4 x c u := by linarith
      positivity
    linarith
  have hR : 27 * urLr x c u / (256 * (x - c) ^ 2) ≤
      2 * (x - c) ^ 2 * urRr x c u / urZr x c (1 / x) ^ 3 := by
    have e : 2 * (x - c) ^ 2 * urRr x c u / urZr x c (1 / x) ^ 3 =
        2 * urLr x c u / ((x - c) ^ 2 * urZr x c (1 / x) ^ 3) := by
      unfold urLr; field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hZ3 : urZr x c (1 / x) ^ 3 ≤ (8 / 3) ^ 3 := pow_le_pow_left₀ (by linarith) hZb' 3
    have : 0 < urLr x c u * (x - c) ^ 2 := by positivity
    nlinarith
  have hE : -(3 / 5) < -((x - c) ^ 2 / urZr x c (1 / x) ^ 2) := by
    rw [neg_lt_neg_iff, div_lt_iff₀ (by positivity)]
    have : (7 / 3) ^ 2 ≤ urZr x c (1 / x) ^ 2 := pow_le_pow_left₀ (by norm_num) hZb 2
    nlinarith
  rw [ur_H1d2_eq he0.ne' (ne_of_gt (by linarith))]
  have e6 : 6 * urW4 x c u * (1 / x) / (7 * (x - c)) = 6 * urW4 x c u / (7 * (x - c) * x) := by
    field_simp
  rw [e6]
  linarith only [hC, hWd2, hR, hE]

/-- `(H₁)_rr > 1/2` on the rectangle: it increases from its value at `r = 1/x`. -/
theorem ur_H1d2_gt {x c u r : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (hr : 1 / x ≤ r) (hr2 : r ≤ 5 / 6) :
    1 / 2 < urH1d2 x c u r :=
  lt_of_lt_of_le (ur_H1d2_edge hx hx2 hc hc2 hu hu2)
    (ss_le_of_deriv hr (fun s hs => ur_hd_H1d2 (by linarith [(ur_Zb hx hx2 hc hc2 hs.1).2.1]))
      (fun s hs => (ur_H1d3_pos hx hx2 hc hc2 hu hu2 hs.1.le (hs.2.le.trans hr2)).le))

/-- `H₀` is at most its larger endpoint value on `[r₀, r₁] ⊆ [1/x, 5/6]`. -/
theorem ur_H0_le_max {x c u r0 r r1 : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (h0 : 1 / x ≤ r0) (h01 : r0 ≤ r)
    (h1 : r ≤ r1) (h15 : r1 ≤ 5 / 6) :
    urH0 x c u r ≤ max (urH0 x c u r0) (urH0 x c u r1) :=
  ur_le_max_of_deriv2 h01 h1
    (fun s hs => ur_hd_H0 (by linarith [(ur_Zb hx hx2 hc hc2 (h0.trans hs.1)).2.1]))
    (fun s hs => ur_hd_H0d1 (by linarith [(ur_Zb hx hx2 hc hc2 (h0.trans hs.1)).2.1]))
    (fun s hs => by linarith [ur_H0d2_gt hx hx2 hc hc2 hu hu2 (h0.trans hs.1) (hs.2.trans h15)])

/-- `H₁` is at most its larger endpoint value on `[r₀, r₁] ⊆ [1/x, 5/6]`. -/
theorem ur_H1_le_max {x c u r0 r r1 : ℝ} (hx : 13 / 6 ≤ x) (hx2 : x ≤ 12 / 5) (hc : 5 / 8 ≤ c)
    (hc2 : c ≤ 7 / 8) (hu : 3 / 4 ≤ u) (hu2 : u ≤ 4 / 5) (h0 : 1 / x ≤ r0) (h01 : r0 ≤ r)
    (h1 : r ≤ r1) (h15 : r1 ≤ 5 / 6) :
    urH1 x c u r ≤ max (urH1 x c u r0) (urH1 x c u r1) :=
  ur_le_max_of_deriv2 h01 h1
    (fun s hs => ur_hd_H1 (by linarith [(ur_Zb hx hx2 hc hc2 (h0.trans hs.1)).2.1]))
    (fun s hs => ur_hd_H1d1 (by linarith [(ur_Zb hx hx2 hc hc2 (h0.trans hs.1)).2.1]))
    (fun s hs => by linarith [ur_H1d2_gt hx hx2 hc hc2 hu hu2 (h0.trans hs.1) (hs.2.trans h15)])

end SmoothedOctagon
