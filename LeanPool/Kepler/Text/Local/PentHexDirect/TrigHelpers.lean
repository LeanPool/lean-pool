/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.Scs.ConcreteSystems

/-!
# Trig Helpers

Kepler.Text.Local.PentHexDirect.TrigHelpers:
  Clean standalone extraction of the exact 14 tiny utility lemmas from
  LocalAuto11/19/22/38 consumed outside `Local*` (by TaumMonoBridge,
  LpGeoIneq106, LpModelSatXYapexIvt). Zero imports of LocalAuto2..38.
-/

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text Kepler.Geom

/-! ### 1. From LocalAuto19 (1 lemma): `taum_sym_cases2_p19` -/

private theorem dihY_swap23 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX]; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX4]; ring
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)
      = dihXf (a * a) (c * c) (b * b) (d * d) (f * f) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f),
      hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)]

theorem taum_sym_cases2_p19 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y1 y3 y5 y4 y6 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y1 y2 y6 y4 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y2 y1 y6 y5 y4 = taum y1 y2 y3 y4 y5 y6 := by
  have e1 := dihY_swap23 y2 y1 y3 y5 y4 y6
  have e2 := dihY_swap23 y1 y3 y2 y4 y6 y5
  have e3 := dihY_swap23 y3 y2 y1 y6 y5 y4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [taum, solY, lnazim, e1, e2, e3] <;> ring

/-! ### 2. From LocalAuto22 (6 lemmas): `xrr` / `delta` dim-reduction & `dih_y_mono` -/

theorem xrr_sym_p22 (y1 y2 y6 : ℝ) : xrr y1 y2 y6 = xrr y2 y1 y6 := by
  unfold xrr; ring

theorem derived_form_xrr_p22 (y1 y2 y6 : ℝ) :
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      Set.univ := by
  intro _
  have hfn : (fun q => xrr y1 y2 q) = fun q =>
      (4 / (y1 * y2)) * (q * q) + (8 - 4 * (y1 * y1 + y2 * y2) / (y1 * y2)) := by
    funext q; unfold xrr; field_simp; ring
  rw [hfn]
  have hd : HasDerivWithinAt (fun q : ℝ => (4 / (y1 * y2)) * (q * q))
      ((4 / (y1 * y2)) * (1 * y6 + y6 * 1)) Set.univ y6 :=
    ((hasDerivWithinAt_id y6 Set.univ).mul (hasDerivWithinAt_id y6 Set.univ)).const_mul _
  exact (hd.add (hasDerivWithinAt_const y6 Set.univ _)).congr_deriv (by ring)

theorem delta_x_xrr_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hy3 : y3 ≠ 0) :
    deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2 := by
  unfold xrr deltaY deltaX
  field_simp
  ring

theorem delta_x4_dim_reduction_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0)
    (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) :
    deltaX4 4 4 4 (8 * (1 - (y2 * y2 + y3 * y3 - y4 * y4) / (2 * y2 * y3)))
        (8 * (1 - (y1 * y1 + y3 * y3 - y5 * y5) / (2 * y1 * y3)))
        (8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))) =
      16 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3) := by
  unfold deltaX4 yOfX
  field_simp
  ring

theorem xrr_bounds_2_p22 (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6) :
    (0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) ↔
      0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16) := by
  have hden : 0 < y1 * y2 := mul_pos hy1 hy2
  have h1 : xrr y1 y2 y6 = 4 * ((y6 + y2 - y1) * (y6 - y2 + y1)) / (y1 * y2) := by
    unfold xrr; field_simp; ring
  have h2 : 16 - xrr y1 y2 y6 = 4 * ((y6 + y2 + y1) * (y2 + y1 - y6)) / (y1 * y2) := by
    unfold xrr; field_simp; ring
  have hups : upsX (y1 * y1) (y2 * y2) (y6 * y6) =
      (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) * (y6 - y2 + y1) := by
    unfold upsX; ring
  have hsum : 0 < y6 + y2 + y1 := by linarith
  constructor
  · intro hu
    rw [hups] at hu
    have htri : 0 < y2 + y1 - y6 ∧ 0 < y6 + y2 - y1 ∧ 0 < y6 - y2 + y1 := by
      by_contra h
      push Not at h
      by_cases hA : y2 + y1 - y6 ≤ 0
      · have hB : 0 < y6 + y2 - y1 := by linarith
        have hC : 0 < y6 - y2 + y1 := by linarith
        have : (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) * (y6 - y2 + y1) ≤ 0 := by
          have : (y6 + y2 + y1) * (y2 + y1 - y6) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsum.le hA
          have : (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg this hB.le
          exact mul_nonpos_of_nonpos_of_nonneg this hC.le
        linarith
      · push Not at hA
        by_cases hB : y6 + y2 - y1 ≤ 0
        · have hC : 0 < y6 - y2 + y1 := by linarith
          have h12 : 0 < (y6 + y2 + y1) * (y2 + y1 - y6) := mul_pos hsum hA
          have : (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) * (y6 - y2 + y1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h12.le hB) hC.le
          linarith
        · push Not at hB
          have hC : y6 - y2 + y1 ≤ 0 := h hA hB
          have h123 : 0 < (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) :=
            mul_pos (mul_pos hsum hA) hB
          have : (y6 + y2 + y1) * (y2 + y1 - y6) * (y6 + y2 - y1) * (y6 - y2 + y1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h123.le hC
          linarith
    rcases htri with ⟨ht1, ht2, ht3⟩
    constructor
    · rw [h1]; exact div_pos (by positivity) hden
    · have : 0 < 16 - xrr y1 y2 y6 := by rw [h2]; exact div_pos (by positivity) hden
      linarith
  · rintro ⟨hp, hlt⟩
    rw [h1] at hp
    have h16 : 0 < 16 - xrr y1 y2 y6 := by linarith
    rw [h2] at h16
    have hAB : 0 < (y6 + y2 - y1) * (y6 - y2 + y1) := by
      have := (div_pos_iff_of_pos_right hden).mp hp; nlinarith
    have hCD : 0 < (y6 + y2 + y1) * (y2 + y1 - y6) := by
      have := (div_pos_iff_of_pos_right hden).mp h16; nlinarith
    rw [hups, mul_assoc]
    exact mul_pos hCD hAB

private theorem atn2_eq_arctan_of_pos {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  by_cases h1 : |B| < A
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0 < B
    · simp only [h2, ↓reduceIte]
      have hBne : 0 < B / A := div_pos h2 hA
      have hinv := Real.arctan_inv_of_pos hBne
      rw [inv_div] at hinv
      linarith
    · simp only [h2, ↓reduceIte]
      have hBneg : B < 0 := by
        rcases lt_or_eq_of_le (not_lt.mp h2) with hlt | heq
        · exact hlt
        · exfalso; apply h1; rw [heq, abs_zero]; exact hA
      simp only [hBneg, ↓reduceIte]
      have hpos : 0 < (-B) / A := div_pos (neg_pos.mpr hBneg) hA
      have hinv := Real.arctan_inv_of_pos hpos
      rw [inv_div, div_neg, Real.arctan_neg, neg_div, Real.arctan_neg] at hinv
      linarith

private theorem dihXf_ratio_le {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 < x1)
    (h44 : x4 ≤ x4') (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd' : 0 < deltaX x1 x2 x3 x4' x5 x6) :
    -(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤
      -(deltaX4 x1 x2 x3 x4' x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := by
  have hinv : (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 =
      (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 := by
    simp only [deltaX, deltaX4]; ring
  have hsub : deltaX4 x1 x2 x3 x4' x5 x6 = deltaX4 x1 x2 x3 x4 x5 x6 - 2 * x1 * (x4' - x4) := by
    simp only [deltaX4]; ring
  have hmid : 2 * (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6) =
      (deltaX4 x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4' x5 x6) * (x4' - x4) := by
    simp only [deltaX, deltaX4]; ring
  have hdec : deltaX4 x1 x2 x3 x4' x5 x6 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by nlinarith
  have hs0 : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  have hs1 : 0 < 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 := by positivity
  rcases le_or_gt 0 (deltaX4 x1 x2 x3 x4' x5 x6) with hP1 | hP1
  · have hP0 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := hP1.trans hdec
    have hDle : deltaX x1 x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4' x5 x6 := by nlinarith
    have hsq : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤
        Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := Real.sqrt_le_sqrt (by nlinarith)
    refine le_trans ((div_le_div_iff₀ (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr hs0)).mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
      ((div_le_div_iff₀ (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr hs1)).mpr
        (mul_le_mul_of_nonpos_left hsq (by linarith)))
  · rcases le_or_gt 0 (deltaX4 x1 x2 x3 x4 x5 x6) with hP0 | hP0
    · have hL : -(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hR : 0 ≤ -(deltaX4 x1 x2 x3 x4' x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)
        :=
        div_nonneg (by linarith) (Real.sqrt_nonneg _)
      linarith
    · have hDle : deltaX x1 x2 x3 x4' x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by nlinarith
      have hsqnum : (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) ≤
          (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2 * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
        have hcert : (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6) *
            ((deltaX4 x1 x2 x3 x4' x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6) *
            (4 * x1) ≤ 0 := by
          have hpos : 0 ≤ (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 :=
            by
            nlinarith
          have hp1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hDle) hpos
          exact mul_nonpos_of_nonpos_of_nonneg hp1 (by linarith)
        linear_combination (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) * hinv + hcert
      have hA2 : (-(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
        ≤
          (-(deltaX4 x1 x2 x3 x4' x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)) ^ 2 := by
        rw [div_pow, div_pow, neg_sq, neg_sq, Real.sq_sqrt hs0.le, Real.sq_sqrt hs1.le]
        exact (div_le_div_iff₀ hs0 hs1).mpr hsqnum
      exact (abs_le_of_sq_le_sq' hA2
        (div_nonneg (by linarith) (Real.sqrt_nonneg _))).2

theorem dih_y_mono_p22 (y1 y2 y3 y4 y5 y6 y4' : ℝ)
    (hle : y4 ≤ y4') (hy1 : 0 < y1) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (_hd' : 0 ≤ deltaY y1 y2 y3 y4' y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 ≤ dihY y1 y2 y3 y4' y5 y6 := by
  have hx1 : 0 < y1 * y1 := mul_pos hy1 hy1
  have h44 : y4 * y4 ≤ y4' * y4' := by nlinarith
  change dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤
    dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6)
  unfold dihXf
  have hs0 : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    :=
    mul_pos (by positivity) hd
  rcases lt_or_ge 0 (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6)) with hD1
    | hD1
  · have hs1 : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 *
    y6) :=
      by positivity
    rw [atn2_eq_arctan_of_pos (Real.sqrt_pos.mpr hs0), atn2_eq_arctan_of_pos (Real.sqrt_pos.mpr
      hs1)]
    linarith [Real.arctan_le_arctan_iff.mpr (dihXf_ratio_le hx1 h44 hd hD1)]
  · have hP1le : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) ≤ 0 := by
      by_contra hcon
      have hcon' : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) :=
        lt_of_not_ge hcon
      have hsub : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) =
          deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
            2 * (y1 * y1) * (y4' * y4' - y4 * y4) := by simp only [deltaX4]; ring
      have hmid : 2 * (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6) -
          deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
          (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
           deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6)) *
            (y4' * y4' - y4 * y4) := by simp only [deltaX, deltaX4]; ring
      have hP0pos : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
        nlinarith
      have hprod2 : 0 ≤ (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
          deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6)) *
          (y4' * y4' - y4 * y4) := mul_nonneg (by linarith) (by linarith)
      unfold deltaY at hd
      linarith
    have hz : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5)
      (y6 * y6)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by nlinarith)
    rw [hz, atn2_eq_arctan_of_pos (Real.sqrt_pos.mpr hs0)]
    have hArcL : Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
      /
        Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 *
          y6))) ≤
        Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    unfold atn2
    split_ifs with hb1 hb2 hb3
    · linarith [abs_nonneg (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 *
      y6))), hArcL]
    · simp only [zero_div, Real.arctan_zero]; linarith
    · linarith
    · linarith [Real.pi_pos, hArcL]

/-! ### 3. From LocalAuto38 (1 lemma): `DELTA_Y_POS_4POINTS` -/

theorem DELTA_Y_POS_4POINTS (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) := by
  let u : Fin 3 → ℝ := (v1 - v0 : V3)
  let v : Fin 3 → ℝ := (v2 - v0 : V3)
  let w : Fin 3 → ℝ := (v3 - v0 : V3)
  have hsq : ∀ x : V3, ‖x‖ ^ 2 = ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hd : ∀ a b : V3, dist a b * dist a b =
      (((b - a : V3) : Fin 3 → ℝ) ⬝ᵥ ((b - a : V3) : Fin 3 → ℝ)) := fun a b => by
    rw [dist_eq_norm, ← pow_two, norm_sub_rev, hsq]
  have h1 := hd v0 v1
  have h2 := hd v0 v2
  have h3 := hd v0 v3
  have h4 : dist v2 v3 * dist v2 v3 = (w - v) ⬝ᵥ (w - v) := by
    have := hd v2 v3
    have hsub : ((v3 - v2 : V3) : Fin 3 → ℝ) = w - v := by ext i; simp [w, v]
    rwa [hsub] at this
  have h5 : dist v1 v3 * dist v1 v3 = (w - u) ⬝ᵥ (w - u) := by
    have := hd v1 v3
    have hsub : ((v3 - v1 : V3) : Fin 3 → ℝ) = w - u := by ext i; simp [w, u]
    rwa [hsub] at this
  have h6 : dist v1 v2 * dist v1 v2 = (v - u) ⬝ᵥ (v - u) := by
    have := hd v1 v2
    have hsub : ((v2 - v1 : V3) : Fin 3 → ℝ) = v - u := by ext i; simp [v, u]
    rwa [hsub] at this
  have hdet : deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3) (dist v1 v3) (dist v1 v2) =
      4 * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
           u 2 * (v 0 * w 1 - v 1 * w 0)) ^ 2 := by
    unfold deltaY deltaX
    rw [h1, h2, h3, h4, h5, h6]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  rw [hdet]
  positivity

/-! ### 4. From LocalAuto11 (6 declarations): `deltaX1f_p11` & `edge2FlatD_x1f_p11` kit -/

/-- Partial derivative of the tetrahedral determinant in its first squared edge length. -/
noncomputable def deltaX1f_p11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4 * (-x1 + x2 + x3 - x4 + x5 + x6) - x1 * x4 +
    x2 * x5 + x3 * x6 - x2 * x6 - x3 * x5

/-- Larger quadratic root for the first squared edge length at a prescribed determinant. -/
noncomputable def edge2FlatD_x1f_p11 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  quadraticRootPlus x4 (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
    (d - deltaX 0 x2 x3 x4 x5 x6)

theorem delta_x1_decreasing_p11 {x1 x2 x3 x4 x5 x6 x1' : ℝ} (hle : x1 ≤ x1')
    (hx4 : 0 ≤ x4) :
    deltaX1f_p11 x1' x2 x3 x4 x5 x6 ≤ deltaX1f_p11 x1 x2 x3 x4 x5 x6 := by
  have hid : deltaX1f_p11 x1 x2 x3 x4 x5 x6 - deltaX1f_p11 x1' x2 x3 x4 x5 x6 =
      2 * x4 * (x1' - x1) := by simp only [deltaX1f_p11]; ring
  nlinarith

theorem edge2_flatD_x1_expanded_p11 (d x2 x3 x4 x5 x6 : ℝ) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 =
      (deltaX1f_p11 0 x2 x3 x4 x5 x6 +
        Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d)) /
        (2 * x4) := by
  unfold edge2FlatD_x1f_p11 quadraticRootPlus
  have hid : (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2 - 4 * x4 * (d - deltaX 0 x2 x3 x4 x5 x6) =
      upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d := by
    simp only [deltaX1f_p11, deltaX, upsX]; ring
  rw [hid, neg_neg]

theorem edge2_flatD_x1_continuous_p11 {x2 x3 x4 x5 x6 : ℝ}
    (_h1 : 0 < upsX x2 x3 x4) (_h2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) :
    ContinuousAt (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) x2 := by
  have hfun : (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) =
      (fun q => (deltaX1f_p11 0 q x3 x4 x5 x6 +
        Real.sqrt (upsX q x3 x4 * upsX x4 x5 x6)) / (2 * x4)) := by
    funext q
    have hrw := edge2_flatD_x1_expanded_p11 0 q x3 x4 x5 x6
    simp only [mul_zero, sub_zero] at hrw
    exact hrw
  rw [hfun]
  have hpoly : ContinuousAt (fun q => deltaX1f_p11 0 q x3 x4 x5 x6) x2 := by
    simp only [deltaX1f_p11]; fun_prop
  have hups : ContinuousAt (fun q => upsX q x3 x4) x2 := by
    simp only [upsX]; fun_prop
  exact (hpoly.add (hups.mul continuousAt_const).sqrt).div continuousAt_const
    (mul_ne_zero two_ne_zero (ne_of_gt hx4))

theorem edge2_flatD_x1_works_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ upsX x2 x3 x4) (h2 : 0 ≤ upsX x4 x5 x6) (hx4 : x4 ≠ 0) :
    deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0 := by
  rw [edge2_flatD_x1_expanded_p11]
  simp only [mul_zero, sub_zero]
  have hD : 0 ≤ upsX x2 x3 x4 * upsX x4 x5 x6 := mul_nonneg h1 h2
  have hsq : Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6) ^ 2 = upsX x2 x3 x4 * upsX x4 x5 x6 :=
    Real.sq_sqrt hD
  have hden : (2 * x4) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hx4)
  have hmul : (2 * x4) ^ 2 * deltaX ((deltaX1f_p11 0 x2 x3 x4 x5 x6 +
      Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6)) / (2 * x4)) x2 x3 x4 x5 x6 =
      -x4 * (Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6) ^ 2 - upsX x2 x3 x4 * upsX x4 x5 x6) := by
    simp only [deltaX, deltaX1f_p11, upsX]
    field_simp
    ring
  rw [hsq, sub_self, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hden

end Kepler.Text.Local.PentHexDirect
