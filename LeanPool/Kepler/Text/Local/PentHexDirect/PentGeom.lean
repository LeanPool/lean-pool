/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Azim
public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Local.Scs.Defs
public import LeanPool.Kepler.Text.Local.PentHexDirect.VarPoly5

/-!
# Pent Geom

Kepler.Text.Local.PentHexDirect.PentGeom

  Standalone 5-gon Geometry Bridge:
  - Extracts cyclic `v : Fin 5 → V3` in `Poly5 d_min` from `ConvexLocalFan V E FF` (`V.ncard = 5`),
    proving `tauFun V E FF = tau5 v`.
  - Proves the exact 3-triangle fan split (`poly5_fan_split`) and the exact 1-ear + 4-triangle
    Lagrange telescoping identity (`poly5_ear_quad_lagrange`) on `Poly5`.

  Imports ONLY `Kepler.Geom.*`, `Kepler.Text.Fan`, `Kepler.Text.LocalAuto1`, and `VarPoly5`.
  ZERO imports from `LocalAuto2..38`, `LocalConcl`, or `Nli`.
  Zero `sorry`, zero `native_decide`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Complex


namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Constant Bridges (`sol0V = sol0`, `rhoV = rho`) -/

lemma sol0V_eq_sol0 : sol0V = sol0 := by
  unfold sol0V sol0 solY; rw [dihY_regular_eq_arccos]; ring

lemma rhoV_eq_rho (y : ℝ) : rhoV y = rho y := by
  unfold rhoV rho const1
  rw [show solY 2 2 2 2 2 2 = sol0 from sol0V_eq_sol0,
      show (2 : ℝ) * h0 - 2 = 2.52 - 2 by unfold h0; norm_num]
  ring

/-! ## 2. Frame Bridge: `azim`, `det3`, `dihTri`, and `Collinear3` -/

lemma not_collinear3_of_cross3_pos {a b : V3} (ha : a ≠ 0) (hc : 0 < ‖cross3 a b‖) :
    ¬ Collinear3 0 a b := by
  intro hcol
  obtain ⟨t, ht⟩ := (collinear3_iff_smul ha).mp hcol
  have hb : b = t • a := by simpa [sub_zero] using ht
  have h0 : cross3 a b = 0 := by
    rw [hb]; ext i; fin_cases i <;> simp [cross3, PiLp.smul_apply] <;> ring
  rw [h0, norm_zero] at hc; linarith

private lemma cross3_eq_crossProduct (a b : V3) : (cross3 a b).ofLp = crossProduct a.ofLp b.ofLp :=
  by
  ext i; fin_cases i <;> simp [cross3, crossProduct]
private lemma det3_orthonormal3_pos {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) : 0 < det3 e1 e2 e3
  := by
  rw [det3_cyclic, det3_cyclic]; unfold det3; rw [dot3_eq_dotProduct, dotProduct_comm,
    cross3_eq_crossProduct]
  exact he.2.2.2.2.2.2
private lemma det3_add_mid (a b1 b2 c : V3) : det3 a (b1 + b2) c = det3 a b1 c + det3 a b2 c := by
  rw [det3_cyclic, det3_add_left, det3_cyclic, det3_cyclic, det3_cyclic b2, det3_cyclic c]
private lemma det3_add_right (a b c1 c2 : V3) : det3 a b (c1 + c2) = det3 a b c1 + det3 a b c2 := by
  rw [det3_cyclic, det3_cyclic, det3_add_left, det3_cyclic, det3_cyclic c2]

private lemma det3_frame_rep {e1 e2 e3 w w1 w2 : V3} {nw r1 r2 ψ1 ψ2 h1 h2 : ℝ}
    (hw : w = nw • e3) (hw1 : w1 = (r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2 + h1 • w)
    (hw2 : w2 = (r2 * Real.cos ψ2) • e1 + (r2 * Real.sin ψ2) • e2 + h2 • w) :
    det3 w w1 w2 = nw * r1 * r2 * Real.sin (ψ2 - ψ1) * det3 e1 e2 e3 := by
  have hd_w1 : det3 w w1 w2 = det3 w ((r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2) w2 := by
    rw [hw1, det3_add_mid, det3_smul_mid, det3_cyclic w w w2, det3_cyclic w w2 w, det3_self_right,
      mul_zero, add_zero]
  rw [hd_w1, hw2, det3_add_right, det3_smul_right, det3_cyclic w _ w, det3_self_right, mul_zero,
    add_zero, hw, det3_smul_left,
    det3_add_mid, det3_add_right, det3_add_right, det3_smul_mid, det3_smul_mid, det3_smul_mid,
      det3_smul_mid,
    det3_smul_right, det3_smul_right, det3_smul_right, det3_smul_right, det3_self_right,
      det3_self_right,
    det3_swap e3 e1 e2, det3_cyclic e3 e1 e2, Real.sin_sub]; ring

private lemma cross3_dot_frame_rep {e1 e2 e3 w w1 w2 : V3} {nw r1 r2 ψ1 ψ2 h1 h2 : ℝ}
    (he : Orthonormal3 e1 e2 e3) (hw : w = nw • e3)
    (hw1 : w1 = (r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2 + h1 • w)
    (hw2 : w2 = (r2 * Real.cos ψ2) • e1 + (r2 * Real.sin ψ2) • e2 + h2 • w) :
    dot3 (cross3 w w1) (cross3 w w2) = nw ^ 2 * r1 * r2 * Real.cos (ψ2 - ψ1) := by
  have d := dot3_eq_dotProduct
  have h11 : dot3 e1 e1 = 1 := d _ _ ▸ he.1; have h22 : dot3 e2 e2 = 1 := d _ _ ▸ he.2.1; have h33 :
    dot3 e3 e3 = 1 := d _ _ ▸ he.2.2.1
  have h12 : dot3 e1 e2 = 0 := d _ _ ▸ he.2.2.2.1; have h13 : dot3 e1 e3 = 0 := d _ _ ▸
    he.2.2.2.2.1; have h23 : dot3 e2 e3 = 0 := d _ _ ▸ he.2.2.2.2.2.1
  have h21 : dot3 e2 e1 = 0 := dot3_comm e1 e2 ▸ h12; have h31 : dot3 e3 e1 = 0 := dot3_comm e1 e3 ▸
    h13; have h32 : dot3 e3 e2 = 0 := dot3_comm e2 e3 ▸ h23
  rw [dot3_cross3_cross3, dot3_comm w1 w,
    show dot3 w w = nw ^ 2 by rw [hw, dot3_smul_left, dot3_smul_right, h33]; ring,
    show dot3 w w1 = h1 * nw ^ 2 by simp only [hw1, hw, dot3_add_right, dot3_smul_left,
      dot3_smul_right, h31, h32, h33]; ring,
    show dot3 w w2 = h2 * nw ^ 2 by simp only [hw2, hw, dot3_add_right, dot3_smul_left,
      dot3_smul_right, h31, h32, h33]; ring,
    show dot3 w1 w2 = r1 * r2 * Real.cos (ψ2 - ψ1) + h1 * h2 * nw ^ 2 by
      simp only [hw1, hw2, dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right, hw, h11,
        h22, h33, h12, h21, h13, h31, h23, h32, Real.cos_sub]; ring]
  ring

private lemma azim_frame_spec_p {v w w1 w2 : V3} (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w
  w2)
    {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) :
    ∃ ψ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧
      zOf e1 e2 (w1 - v) = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * I) ∧
      zOf e1 e2 (w2 - v) = (r2 : ℂ) * Complex.exp (((ψ + azim v w w1 w2 : ℝ) : ℂ) * I) := by
  obtain ⟨-, -, _, _, hframes⟩ := azim_master v w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  exact ⟨ψ, r1, r2, hr1 h1, hr2 h2, zOf_of_rep he hax rep1, zOf_of_rep he hax rep2⟩

private lemma exp_pos_mul_eq_p {r1 r2 θ1 θ2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : (r1 : ℂ) * Complex.exp ((θ1 : ℂ) * I) = (r2 : ℂ) * Complex.exp ((θ2 : ℂ) * I)) :
    Complex.exp ((θ1 : ℂ) * I) = Complex.exp ((θ2 : ℂ) * I) := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1, abs_of_pos hr2,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  rw [hn] at h; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr2)) h

private lemma exp_real_I_eq_imp {a b : ℝ} (h : Complex.exp ((a : ℂ) * I) = Complex.exp ((b : ℂ) *
  I)) :
    ∃ n : ℤ, a = b + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
  exact ⟨n, by linarith⟩

theorem azim_add_of_le_p {v w w1 u w2 : V3} (hw : w ≠ v)
    (h1 : ¬ Collinear3 v w w1) (hu : ¬ Collinear3 v w u) (h2 : ¬ Collinear3 v w w2) (hle : azim v w
      w1 u ≤ azim v w w1 w2) :
    azim v w w1 w2 = azim v w w1 u + azim v w u w2 := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hw)
  have hax : (w - v : V3) = dist w v • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, r1, ru, hr1, hru, hz1, hzu⟩ := azim_frame_spec_p h1 hu hon hax hw
  obtain ⟨ψ2, r1', r2, hr1', hr2, hz1', hz2⟩ := azim_frame_spec_p h1 h2 hon hax hw
  obtain ⟨ψ', ru', r2', hru', hr2', hzu', hz2'⟩ := azim_frame_spec_p hu h2 hon hax hw
  have hψ1 := exp_pos_mul_eq_p hr1 hr1' (hz1.symm.trans hz1')
  have hE2 := exp_pos_mul_eq_p hru hru' (hzu.symm.trans hzu')
  have hE1' := exp_pos_mul_eq_p hr2 hr2' (hz2.symm.trans hz2')
  have hexp_add : ∀ a b : ℝ, Complex.exp (((a + b : ℝ) : ℂ) * I) = Complex.exp ((a : ℂ) * I) *
    Complex.exp ((b : ℂ) * I) := fun a b => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hexp_add, hexp_add] at hE1'; rw [hexp_add] at hE2; rw [← hψ1, ← hE2] at hE1'
  have hE3 : Complex.exp ((azim v w w1 w2 : ℂ) * I) = Complex.exp (((azim v w w1 u + azim v w u w2 :
    ℝ) : ℂ) * I) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [hE1', mul_assoc, ← hexp_add])
  obtain ⟨n, hre⟩ := exp_real_I_eq_imp hE3; have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hre, hle, hpi, azim_nonneg v w w1 u, azim_lt_two_pi v w u w2]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hre, hpi, azim_nonneg v w w1 u, azim_nonneg v w u w2, azim_lt_two_pi v w w1 w2]
  rw [hn0] at hre; simpa using hre

/-- From `azim 0 w w1 w2 ≤ π`, we get BOTH `0 ≤ det3 w w1 w2` AND `azim 0 w w1 w2 = dihTri w w1 w2`!
-/
theorem det3_nonneg_and_dihTri_of_azim_le_pi {w w1 w2 : V3} (hw : w ≠ 0)
    (hc1 : 0 < ‖cross3 w w1‖) (hc2 : 0 < ‖cross3 w w2‖)
    (hle : azim 0 w w1 w2 ≤ Real.pi) :
    0 ≤ det3 w w1 w2 ∧ azim 0 w w1 w2 = dihTri w w1 w2 := by
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul w hw
  have hax : (w - 0 : V3) = dist w 0 • e3 := by simpa [dist_zero_right] using halign
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hw
  have hr1p : 0 < r1 := hr1 (not_collinear3_of_cross3_pos hw hc1)
  have hr2p : 0 < r2 := hr2 (not_collinear3_of_cross3_pos hw hc2)
  have hw1_eq : w1 = (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 + h1f • w := by simpa
    [sub_zero] using rep1
  have hw2_eq : w2 = (r2 * Real.cos (ψ + azim 0 w w1 w2)) • e1 +
      (r2 * Real.sin (ψ + azim 0 w w1 w2)) • e2 + h2f • w := by simpa [sub_zero] using rep2
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdet_eq := det3_frame_rep halign hw1_eq hw2_eq
  rw [show ψ + azim 0 w w1 w2 - ψ = azim 0 w w1 w2 by ring] at hdet_eq
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (azim_nonneg 0 w w1 w2) hle
  have hde := det3_orthonormal3_pos hon
  have hdet_nn : 0 ≤ det3 w w1 w2 := by rw [hdet_eq]; positivity
  refine ⟨hdet_nn, ?_⟩
  have hdot := cross3_dot_frame_rep hon halign hw1_eq hw2_eq
  rw [show ψ + azim 0 w w1 w2 - ψ = azim 0 w w1 w2 by ring] at hdot
  have hnorm1 : ‖cross3 w w1‖ = ‖w‖ * r1 := by
    have hsq := cross3_dot_frame_rep hon halign hw1_eq hw1_eq; rw [dot3_self, sub_self,
      Real.cos_zero] at hsq
    nlinarith [sq_eq_sq₀ hc1.le (mul_pos hnw hr1p).le |>.mp (by linarith : ‖cross3 w w1‖ ^ 2 = (‖w‖
      * r1) ^ 2)]
  have hnorm2 : ‖cross3 w w2‖ = ‖w‖ * r2 := by
    have hsq := cross3_dot_frame_rep hon halign hw2_eq hw2_eq; rw [dot3_self, sub_self,
      Real.cos_zero] at hsq
    nlinarith [sq_eq_sq₀ hc2.le (mul_pos hnw hr2p).le |>.mp (by linarith : ‖cross3 w w2‖ ^ 2 = (‖w‖
      * r2) ^ 2)]
  have hcos_eq : Real.cos (azim 0 w w1 w2) = Real.cos (dihTri w w1 w2) := by
    rw [(cos_sin_dihTri hnw hc1 hc2 hdet_nn).1, hdot, hnorm1, hnorm2]; field_simp [hnw.ne',
      hr1p.ne', hr2p.ne']
  exact Real.injOn_cos ⟨azim_nonneg 0 w w1 w2, hle⟩ (by rw [dihTri_eq_arccos hc1 hc2]; exact
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) hcos_eq

/-- If `w1, w2` satisfy `0 ≤ azim 0 w u w1 < π`, `0 ≤ azim 0 w u w2 ≤ π`, and `0 ≤ det3 w w1 w2`,
then `azim 0 w u w1 ≤ azim 0 w u w2`! -/
lemma azim_le_of_det3_nonneg {w u w1 w2 : V3} (hw : w ≠ 0)
    (hcu : 0 < ‖cross3 w u‖) (hc1 : 0 < ‖cross3 w w1‖) (hc2 : 0 < ‖cross3 w w2‖)
    (h1_lt : azim 0 w u w1 < Real.pi) (_h2_le : azim 0 w u w2 ≤ Real.pi)
    (hdet : 0 ≤ det3 w w1 w2) :
    azim 0 w u w1 ≤ azim 0 w u w2 := by
  have hncu := not_collinear3_of_cross3_pos hw hcu
  have hnc1 := not_collinear3_of_cross3_pos hw hc1
  have hnc2 := not_collinear3_of_cross3_pos hw hc2
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul w hw
  have hax : (w - 0 : V3) = dist w 0 • e3 := by simpa [dist_zero_right] using halign
  obtain ⟨-, -, hu1, hw1f, hframes1⟩ := azim_master 0 w u w1
  obtain ⟨ψ1, ru1, r1, repu1, rep1, hru1, hr1⟩ := hframes1 e1 e2 e3 hon hax hw
  obtain ⟨-, -, hu2, hw2f, hframes2⟩ := azim_master 0 w u w2
  obtain ⟨ψ2, ru2, r2, repu2, rep2, hru2, hr2⟩ := hframes2 e1 e2 e3 hon hax hw
  have hru1p : 0 < ru1 := hru1 hncu; have hru2p : 0 < ru2 := hru2 hncu
  have hr1p : 0 < r1 := hr1 hnc1; have hr2p : 0 < r2 := hr2 hnc2
  have hexp_eq := exp_pos_mul_eq_p hru1p hru2p
    ((zOf_of_rep hon hax repu1).symm.trans (zOf_of_rep hon hax repu2))
  obtain ⟨n, hψ_diff⟩ := exp_real_I_eq_imp hexp_eq
  have hw1_eq : w1 = (r1 * Real.cos (ψ1 + azim 0 w u w1)) • e1 +
      (r1 * Real.sin (ψ1 + azim 0 w u w1)) • e2 + hw1f • w := by simpa [sub_zero] using rep1
  have hw2_eq : w2 = (r2 * Real.cos (ψ2 + azim 0 w u w2)) • e1 +
      (r2 * Real.sin (ψ2 + azim 0 w u w2)) • e2 + hw2f • w := by simpa [sub_zero] using rep2
  have hdet_eq := det3_frame_rep halign hw1_eq hw2_eq
  have hsin_eq : Real.sin (ψ2 + azim 0 w u w2 - (ψ1 + azim 0 w u w1)) =
      Real.sin (azim 0 w u w2 - azim 0 w u w1) := by
    rw [hψ_diff, show ψ2 + azim 0 w u w2 - (ψ2 + ↑n * (2 * Real.pi) + azim 0 w u w1) =
        (azim 0 w u w2 - azim 0 w u w1) + (-n : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
  rw [hsin_eq] at hdet_eq
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hde := det3_orthonormal3_pos hon
  have hsin_nn : 0 ≤ Real.sin (azim 0 w u w2 - azim 0 w u w1) := by
    have hcoeff : 0 < ‖w‖ * r1 * r2 * det3 e1 e2 e3 := by positivity
    nlinarith
  by_contra hlt; push Not at hlt
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (x := azim 0 w u w1 - azim 0 w u w2)
    (by linarith) (by linarith [h1_lt, azim_nonneg 0 w u w2])
  have hneg : Real.sin (azim 0 w u w2 - azim 0 w u w1) = -Real.sin (azim 0 w u w1 - azim 0 w u w2)
    := by
    rw [← Real.sin_neg]; congr 1; ring
  linarith

/-- Pure `nlinarith`: for `a, b, c` in `[2, 2.52]` with edges `dist a b ∈ [2, √8]`, `dist b c ≤ √8`,
and diagonal `dist a c ≥ 2.52`, we ALWAYS have `dihTri a b c < π`! -/
lemma dihTri_lt_pi_of_adj_diag {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖
      ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ Real.sqrt 8) (hbc2 : dist b c ≤ Real.sqrt 8) (hac1 :
      2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) : dihTri a b c < Real.pi := by
  apply lt_of_le_of_ne (by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _); intro hpi
  have hdot_cr : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
    conv_lhs => rw [cross3_antiparallel_of_dihTri_pi hcab hcac hpi]
    rw [dot3_smul_right, dot3_self]; field_simp [hcab.ne']
  have hlag := dot3_cross3_cross3 a b a c; rw [dot3_self, dot3_comm b a] at hlag
  have h2ab := two_dot_eq_norm_sq_sub_dist_sq a b; rw [← dot3_eq_dotProduct] at h2ab
  have h2ac := two_dot_eq_norm_sq_sub_dist_sq a c; rw [← dot3_eq_dotProduct] at h2ac
  have h2bc := two_dot_eq_norm_sq_sub_dist_sq b c; rw [← dot3_eq_dotProduct] at h2bc
  have hcr_prod : ‖a‖ ^ 2 * dot3 b c = dot3 a b * dot3 a c - ‖cross3 a b‖ * ‖cross3 a c‖ := by
    linarith
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hdab_nn : 0 ≤ dot3 a b := by
    have hsq : dist a b ^ 2 ≤ 8 := by
      nlinarith only [hab2, dist_nonneg (x := a) (y := b), Real.sqrt_nonneg 8, hsq8]
    nlinarith only [h2ab, hsq, ha1, hb1]
  have hdbc_nn : 0 ≤ dot3 b c := by
    have hsq : dist b c ^ 2 ≤ 8 := by
      nlinarith only [hbc2, dist_nonneg (x := b) (y := c), Real.sqrt_nonneg 8, hsq8]
    nlinarith only [h2bc, hsq, hb1, hc1]
  have hcross_sq : ∀ x y : V3, ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - dot3 x y ^ 2 := fun x y => by
    rw [← dot3_self (cross3 x y), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm y x]; ring
  rcases le_or_gt (dot3 a c) 0 with hdac_le | hdac_pos
  · have hm := mul_nonpos_of_nonneg_of_nonpos hdab_nn hdac_le
    have hsa := mul_nonneg (sq_nonneg ‖a‖) hdbc_nn
    nlinarith only [hcr_prod, hm, hsa, mul_pos hcab hcac]
  · have hdab_ub : dot3 a b ≤ 0.7 * (‖a‖ * ‖b‖) := by
      have hsq : 4 ≤ dist a b ^ 2 := by nlinarith only [hab1]
      nlinarith only [h2ab, hsq, ha1, ha2, hb1, hb2,
        mul_nonneg (by linarith only [ha2] : 0 ≤ 2.52 - ‖a‖) (by linarith only [ha1] : 0 ≤ ‖a‖ - 2),
        mul_nonneg (by linarith only [hb2] : 0 ≤ 2.52 - ‖b‖) (by linarith only [hb1] : 0 ≤ ‖b‖ - 2),
        mul_nonneg (by linarith only [ha2] : 0 ≤ 2.52 - ‖a‖) (by linarith only [hb2] : 0 ≤ 2.52 -
          ‖b‖)]
    have hdac_ub : dot3 a c ≤ 0.5 * (‖a‖ * ‖c‖) := by
      have hsq : 6.3504 ≤ dist a c ^ 2 := by nlinarith only [hac1]
      nlinarith only [h2ac, hsq, ha1, ha2, hc1, hc2,
        mul_nonneg (by linarith only [ha2] : 0 ≤ 2.52 - ‖a‖) (by linarith only [ha1] : 0 ≤ ‖a‖ - 2),
        mul_nonneg (by linarith only [hc2] : 0 ≤ 2.52 - ‖c‖) (by linarith only [hc1] : 0 ≤ ‖c‖ - 2),
        mul_nonneg (by linarith only [ha2] : 0 ≤ 2.52 - ‖a‖) (by linarith only [hc2] : 0 ≤ 2.52 -
          ‖c‖)]
    have h1 : dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      nlinarith only [hdab_nn, hdab_ub, ha1, hb1]
    have h2 : dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 2 * ‖c‖ ^ 2) := by
      nlinarith only [hdac_pos, hdac_ub, ha1, hc1]
    have h3 : ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖c‖))
      linarith only [this]
    have h4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖))
      linarith only [this]
    have h5 : (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 - (dot3 a b * dot3 a c) ^ 2 =
        ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 - ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 - ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a
          c ^ 2 := by rw [mul_pow, hcross_sq, hcross_sq]; ring
    have ha4_pos : 0 < ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 := mul_pos (mul_pos (pow_pos (by linarith only
      [ha1]) 4) (pow_pos (by linarith only [hb1]) 2)) (pow_pos (by linarith only [hc1]) 2)
    have hsq_lt : (dot3 a b * dot3 a c) ^ 2 < (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by
      linarith only [h3, h4, h5, ha4_pos]
    have hlt_prod : dot3 a b * dot3 a c < ‖cross3 a b‖ * ‖cross3 a c‖ := by
      nlinarith only [hsq_lt, mul_pos hcab hcac, mul_nonneg hdab_nn hdac_pos.le]
    nlinarith only [hcr_prod, hlt_prod, mul_nonneg (sq_nonneg ‖a‖) hdbc_nn]

/-! ## 3. Cyclic 5-Vertex Extraction from `ConvexLocalFan V E FF` (`V.ncard = 5`) -/

private lemma mem_dart1_endpoints5 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V ∧ d.1 ≠ d.2 := by
  have he : {d.1, d.2} ∈ E := hd
  refine ⟨hfan.1 (Set.mem_sUnion.mpr ⟨_, he, by simp⟩),
    hfan.1 (Set.mem_sUnion.mpr ⟨_, he, by simp⟩), fun h => ?_⟩
  have hg := hfan.2.1 {d.1, d.2} he
  have hcard : ({d.1, d.2} : Set V3).ncard = 2 := by rw [Set.ncard_eq_toFinset_card _ hg.1]; exact
    hg.2
  rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at hcard; omega

private lemma sigmaFan_of_two5 {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) : sigmaFan 0 Set.univ E v u = w := by
  have hse : setOfEdge v Set.univ E = ee v E := by ext z; simp [setOfEdge, ee]
  unfold sigmaFan; rw [hse, hee]
  have hnot : ({u, w} : Set V3) ≠ {u} := fun h => hne ((h ▸ (by simp : w ∈ ({u, w} : Set V3)) : w ∈
    ({u} : Set V3)).symm)
  simp only [hnot, ↓reduceIte]
  have hspec := Classical.epsilon_spec (p := fun z => z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
      ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1)
    ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
      rcases hz1 with rfl | rfl
      · exact (hz1ne rfl).elim
      · rfl⟩
  rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
  · exact (hspec.2.1 hzu).elim
  · exact Set.mem_singleton_iff.mp hzw

private lemma dart1_ncard_eq_two_mul_V5 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) : (dart1OfFan V E).ncard = 2 * V.ncard
      := by
  have hfinV := hfan.2.2.1.1; have hfinD := finite_dart1_fan hfan
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) => hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by
        simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun hab => ⟨a, (mem_dart1_endpoints5 hfan hab).1, b, hab, rfl⟩, fun ⟨_, _, _, hw, h⟩ =>
      by cases h; exact hw⟩
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi,
    Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset, _ = ∑ _ ∈ hfinV.toFinset, 2 := Finset.sum_congr rfl fun u hu => by
          rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E) _]; exact hdeg u
            (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne; refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Finset.mem_map] at hp1 hp2; obtain ⟨_, -, rfl⟩ := hp1; obtain ⟨_, -, h2⟩ := hp2;
      exact hne (Prod.mk.inj h2).1.symm

private lemma isCyclic5_has_adj (a b c : Fin 5) (h : IsCyclic5 a b c) :
    (b = a + 1 ∧ c ≠ a) ∨ (c = b + 1 ∧ a ≠ b) ∨ (a = c + 1 ∧ b ≠ c) := by
  revert h; unfold IsCyclic5; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma fin5_add_of (i a b c : Fin 5) (h : a + b = c := by decide) : i + a + b = i + c := by
  rw [add_assoc, h]

private lemma fin5_add0_of (i a b : Fin 5) (h : a + b = 0 := by decide) : i + a + b = i := by
  rw [add_assoc, h, add_zero]

private theorem pentagonVerticesInjective (v : Fin 5 → V3) {V : Set V3}
    (hV : V = Set.range v) (hcard : V.ncard = 5) : Function.Injective v := by
  have hset : (Finset.univ.image v : Set V3) = V := by
    rw [hV]
    ext x
    simp
  intro i j hij
  exact Finset.card_image_iff.mp (by rw [← Set.ncard_coe_finset, hset, hcard]; simp)
    (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- The angle of the pentagon at vertex `i` is the azimuth between its two neighbours. -/
private theorem poly5Angle_eq_azim {e0_hi d_min : ℝ} (hd_min : 2.52 ≤ d_min)
    (vs : Fin 5 → V3) (hnorm : ∀ (i : Fin 5), 2 ≤ ‖vs i‖ ∧ ‖vs i‖ ≤ 2.52)
    (hedge : ∀ (i : Fin 5),
          2 ≤ dist (vs i) (vs (i + 1)) ∧ dist (vs i) (vs (i + 1)) ≤ edgeHi5 e0_hi i)
    (hdiag : ∀ (i : Fin 5), d_min ≤ dist (vs i) (vs (i + 2)))
    (hcr : ∀ {x y : Fin 5}, x ≠ y → 0 < ‖cross3 (vs x) (vs y)‖) (hv_ne0 : ∀ (i : Fin 5), vs i ≠ 0)
    (hconv_i : ∀ (i : Fin 5),
          azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) ≤ Real.pi ∧
            ∀ (j : Fin 5),
              azim 0 (vs i) (vs (i + 1)) (vs j) ≤ azim 0 (vs i) (vs (i + 1)) (vs (i + 4)))
    (hdet : ∀ (a b c : Fin 5), IsCyclic5 a b c → 0 ≤ det3 (vs a) (vs b) (vs c))
    (hedge_sq8 : ∀ (i : Fin 5), dist (vs i) (vs (i + 1)) ≤ √8) (i : Fin 5) :
    poly5Angle vs i = azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) := by
  have hc1 := hcr (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0)); have hc2 := hcr (fin5_ne_add i
    (by decide : (2 : Fin 5) ≠ 0))
  have hc3 := hcr (fin5_ne_add i (by decide : (3 : Fin 5) ≠ 0)); have hc4 := hcr (fin5_ne_add i
    (by decide : (4 : Fin 5) ≠ 0))
  have h12_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2 (le_trans ((hconv_i i).2
    (i + 2)) (hconv_i i).1)).2
  have h12_lt : azim 0 (vs i) (vs (i + 1)) (vs (i + 2)) < Real.pi := by
    rw [h12_eq]; exact dihTri_lt_pi_of_adj_diag (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm
      (i + 1)).2 (hnorm (i + 2)).1 (hnorm (i + 2)).2
      (hedge i).1 (hedge_sq8 i) (by have h := hedge_sq8 (i + 1); rwa [fin5_add_of i 1 1 2] at h)
        (le_trans hd_min (hdiag i)) hc1 hc2
  have hle_23 := azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hc3 h12_lt (le_trans ((hconv_i i).2 (i
    + 3)) (hconv_i i).1) (hdet _ _ _ (isCyclic5_shift i 2 3 (by decide)))
  have hadd1 := azim_add_of_le_p (hv_ne0 i) (not_collinear3_of_cross3_pos (hv_ne0 i) hc1)
    (not_collinear3_of_cross3_pos (hv_ne0 i) hc3) (not_collinear3_of_cross3_pos (hv_ne0 i) hc4)
    ((hconv_i i).2 (i + 3))
  have hadd2 := azim_add_of_le_p (hv_ne0 i) (not_collinear3_of_cross3_pos (hv_ne0 i) hc1)
    (not_collinear3_of_cross3_pos (hv_ne0 i) hc2) (not_collinear3_of_cross3_pos (hv_ne0 i) hc3)
    hle_23
  have h23_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc3 (by
    linarith [azim_nonneg 0 (vs i) (vs (i + 1)) (vs (i + 2)), hadd2,
      (hconv_i i).2 (i + 3), (hconv_i i).1])).2
  have h34_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc3 hc4 (by
    linarith [azim_nonneg 0 (vs i) (vs (i + 1)) (vs (i + 3)), hadd1, (hconv_i i).1])).2
  unfold poly5Angle; linarith

/-- **MAIN EXTRACTION THEOREM**:
Any 5-vertex `ConvexLocalFan V E FF` with `V ⊆ ballAnnulus`, perimeter edges in `[2, 2*h0]`,
and non-edges `≥ d_min` (`2.52 ≤ d_min`) yields a cyclic `v : Fin 5 → V3` with
`v ∈ Poly5 d_min` AND `tauFun V E FF = tau5 v`! -/
theorem convexLocalFan_card5_to_Poly5G {e0_hi d_min : ℝ}
    (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ Real.sqrt 8) (hd_min : 2.52 ≤ d_min)
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → d_min ≤ dist v w)
    (v0 w0 : V3) (hpro_mem : {v0, w0} ∈ E)
    (hpro_bd : 2 ≤ dist v0 w0 ∧ dist v0 w0 ≤ e0_hi)
    (hother : ∀ u w : V3, {u, w} ∈ E → {u, w} ≠ ({v0, w0} : Set V3) →
      2 ≤ dist u w ∧ dist u w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5G e0_hi d_min ∧
      ({v 0, v 1} : Set V3) = {v0, w0} ∧ tauFun V E FF = tau5 v := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan; set f := H.faceMap
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 10 := by rw [← Set.ncard_coe_finset H.darts, hD_coe,
    dart1_ncard_eq_two_mul_V5 hfan hdeg, hcard]
  have hFF_card : FF.ncard = 5 := by have h1 := hdih.1; omega
  have hord : HasOrders f 5 := hFF_card ▸ hdih.2.2.1
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := fun y hy => by
    rw [hFFeq] at hy; obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      exact hnot (by rwa [f.injective (H.faceMap_permutes _ hnot)])
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n => by
    rw [← hD_coe]
    apply hFF_sub_D
    rw [hFFeq]
    exact ⟨n, rfl⟩
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    have hf_eq : f ((f ^ n) x0) = fFanPair 0 V E ((f ^ n) x0) := by
      dsimp [f, H, hypermapOfFan]
      exact apply_extendPerm_of_mem (by rw [Set.Finite.coe_toFinset]; exact hd_in_dart1 n)
    rw [pow_succ', Equiv.Perm.mul_apply, hf_eq]
    rfl
  have hf_mod : ∀ n : ℕ, (f ^ n) x0 = (f ^ (n % 5)) x0 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow,
      Equiv.Perm.one_apply]
  let d : Fin 5 → V3 × V3 := fun i => (f ^ i.val) x0; let v : Fin 5 → V3 := fun i => (d i).1
  have hd_eq : ∀ i : Fin 5, d i = (v i, v (i + 1)) := fun i => Prod.ext rfl (by
    change (d i).2 = ((f ^ (i + 1).val) x0).1; rw [show (i + 1).val = (i.val + 1) % 5 by fin_cases i
      <;> decide, ← hf_mod (i.val + 1), hf_fst])
  have hd_mem_d1 : ∀ i : Fin 5, (v i, v (i + 1)) ∈ dart1OfFan V E := fun i => hd_eq i ▸ hd_in_dart1
    i.val
  have he_mem : ∀ i : Fin 5, {v i, v (i + 1)} ∈ E := fun i => hd_mem_d1 i
  have hFF_range : FF = Set.range d := by
    ext y; rw [hFFeq]; exact ⟨fun ⟨n, hn⟩ => ⟨⟨n % 5, Nat.mod_lt n (by omega)⟩, hn ▸ (hf_mod
      n).symm⟩, fun ⟨i, hi⟩ => ⟨i.val, hi⟩⟩
  have hV_sub : V ⊆ Set.range v := fun u hu => by
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    have hcov := hdih.2.1 x0 hx0D; rw [← hFFeq] at hcov; have huwD : (u, w) ∈ (H.darts : Set (V3 ×
      V3)) := hD_coe ▸ hw
    rw [← hcov] at huwD; rcases huwD with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_range] at hmem; obtain ⟨i, hi⟩ := hmem; exact ⟨i, congrArg Prod.fst hi⟩
    · have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        apply apply_extendPerm_of_mem
        rw [Set.Finite.coe_toFinset]
        exact hD_coe ▸ hFF_sub_D hy
      rw [hn] at hyEq; rw [hFF_range] at hy; obtain ⟨i, rfl⟩ := hy; exact ⟨i, (Prod.mk.inj hyEq).1⟩
  have hrange_sub : Set.range v ⊆ V := by rintro _ ⟨i, rfl⟩; exact (mem_dart1_endpoints5 hfan
    (hd_mem_d1 i)).1
  have hv_inj := pentagonVerticesInjective v (Set.Subset.antisymm hV_sub hrange_sub) hcard
  have hee_eq : ∀ i : Fin 5, ee (v i) E = {v (i + 1), v (i + 4)} := fun i => by
    have hsub2 : ({v (i + 1), v (i + 4)} : Set V3) ⊆ ee (v i) E := fun z hz => by
      rcases hz with rfl | rfl
      · exact he_mem i
      · have h := he_mem (i + 4)
        rwa [fin5_add0_of i 4 1, Set.pair_comm] at h
    have hfin : (ee (v i) E).Finite := hfan.2.2.1.1.subset fun w hw =>
      hfan.1 (Set.mem_sUnion.mpr ⟨{v i, w}, hw, by simp⟩)
    have hc1 := Set.ncard_pair (fun h => absurd (hv_inj h) (by fin_cases i <;> decide) : v (i + 1) ≠
      v (i + 4))
    have hc2 := hdeg (v i) (hrange_sub ⟨i, rfl⟩); exact (Set.eq_of_subset_of_ncard_le hsub2 (by
      omega) hfin).symm
  have hdiag_not_E : ∀ i : Fin 5, {v i, v (i + 2)} ∉ E := fun i h => by
    have hmem : v (i + 2) ∈ ee (v i) E := h; rw [hee_eq i] at hmem
    rcases hmem with h1 | h4 <;> exact absurd (hv_inj ‹_›) (by fin_cases i <;> decide)
  obtain ⟨k0, hk0⟩ := hV_sub (hfan.1 (Set.mem_sUnion.mpr ⟨{v0, w0}, hpro_mem, Set.mem_insert v0 _⟩))
  obtain ⟨s, hs_edge⟩ : ∃ s : Fin 5, ({v s, v (s + 1)} : Set V3) = {v0, w0} := by
    have hw0_ee : w0 ∈ ee (v k0) E := hk0 ▸ hpro_mem; rw [hee_eq k0] at hw0_ee
    rcases hw0_ee with hw1 | hw4
    · exact ⟨k0, by rw [hk0, hw1]⟩
    · exact ⟨k0 + 4, by rw [fin5_add0_of k0 4 1, hk0, hw4, Set.pair_comm]⟩
  have hsq8_le_301 : Real.sqrt 8 ≤ 3.01 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.01)]
    exact Real.sqrt_le_sqrt (by norm_num)
  let vs : Fin 5 → V3 := fun i => v (s + i); let ds : Fin 5 → V3 × V3 := fun i => d (s + i)
  have hvs_inj : Function.Injective vs := fun _ _ h => add_left_cancel (hv_inj h)
  have hs_edge' : ({vs 0, vs 1} : Set V3) = {v0, w0} := by simp only [vs, add_zero]; exact hs_edge
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hnorm : ∀ i : Fin 5, 2 ≤ ‖vs i‖ ∧ ‖vs i‖ ≤ 2.52 := fun i => by
    have hb := hball (hrange_sub ⟨s + i, rfl⟩); simp only [ballAnnulus, Set.mem_sdiff,
      Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hb; exact ⟨hb.2, by
      linarith [hb.1]⟩
  have hedge : ∀ i : Fin 5, 2 ≤ dist (vs i) (vs (i + 1)) ∧ dist (vs i) (vs (i + 1)) ≤ edgeHi5 e0_hi
    i := fun i => by
    unfold edgeHi5; by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte, zero_add]
      have hne : vs 0 ≠ vs 1 := fun h => absurd (hvs_inj h) (by decide)
      rcases (by rw [← hs_edge']; simp : vs 0 ∈ ({v0, w0} : Set V3)) with h1 | h1 <;>
        rcases (by rw [← hs_edge']; simp : vs 1 ∈ ({v0, w0} : Set V3)) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hpro_bd
      · rw [h1, h2, dist_comm]; exact hpro_bd
      · exact absurd (h1.trans h2.symm) hne
    · simp only [ite_eq_right_iff.mpr fun h => absurd h hi0]
      have hne_pro : ({vs i, vs (i + 1)} : Set V3) ≠ {v0, w0} := fun heq => by
        rw [← hs_edge'] at heq
        rcases (by rw [← heq]; simp : vs i ∈ ({vs 0, vs 1} : Set V3)) with h1 | h1
        · exact hi0 (hvs_inj h1)
        · have hi1 := hvs_inj h1; subst hi1
          rcases (by rw [← heq]; simp : vs (1 + 1) ∈ ({vs 0, vs 1} : Set V3)) with h2 | h2 <;> exact
            absurd (hvs_inj h2) (by decide)
      have h := hother (vs i) (vs (i + 1)) (by have := he_mem (s + i); rwa [add_assoc] at this)
        hne_pro; exact ⟨h.1, by linarith [h.2]⟩
  have hdiag : ∀ i : Fin 5, d_min ≤ dist (vs i) (vs (i + 2)) := fun i =>
    hdiag_in (vs i) (vs (i + 2)) (fun h => absurd (hvs_inj h) (by fin_cases i <;> decide))
      (hrange_sub ⟨s + i, rfl⟩) (hrange_sub ⟨s + (i + 2), rfl⟩)
      (by have := hdiag_not_E (s + i); rwa [add_assoc] at this)
  have hcr : ∀ {x y : Fin 5}, x ≠ y → 0 < ‖cross3 (vs x) (vs y)‖ := fun hxy =>
    cross3_pos_of_bounds_G (le_trans he_hi hsq8_le_301) (by linarith) hnorm hedge hdiag hxy
  have hv_ne0 : ∀ i : Fin 5, vs i ≠ 0 := fun i => norm_pos_iff.mp (by linarith [(hnorm i).1])
  have hA : ∀ i : Fin 5, azimInFan (ds i) E = azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) ∧
      wedgeInFanGe (ds i) E = wedgeGe 0 (vs i) (vs (i + 1)) (vs (i + 4)) := fun i => by
    have hsig := sigmaFan_of_two5 hfan (v := vs i) (u := vs (i + 1)) (w := vs (i + 4))
      (fun h => absurd (hvs_inj h) (by fin_cases i <;> decide)) (by have h := hee_eq (s + i); simpa
        only [vs, add_assoc] using h)
    have hdeq' : ds i = (vs i, vs (i + 1)) := by have h := hd_eq (s + i); simpa only [ds, vs,
      add_assoc] using h
    rw [hdeq']
    have hgt : 1 < (ee (vs i) E).ncard := by
      rw [hdeg (vs i) (hrange_sub ⟨s + i, rfl⟩)]
      omega
    exact ⟨by unfold azimInFan; simp [hgt, hsig], by unfold wedgeInFanGe; simp [hgt, hsig]⟩
  have hconv_i : ∀ i : Fin 5, azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) ≤ Real.pi ∧
      ∀ j : Fin 5, azim 0 (vs i) (vs (i + 1)) (vs j) ≤ azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) :=
        fun i => by
    have hc := hconv (ds i) (by rw [hFF_range]; exact ⟨s + i, rfl⟩); rw [(hA i).1, (hA i).2] at hc;
      exact ⟨hc.1, fun j => (hc.2 (hrange_sub ⟨s + j, rfl⟩)).2⟩
  have hdet_adj : ∀ i j : Fin 5, 0 ≤ det3 (vs i) (vs (i + 1)) (vs j) := fun i j => by
    by_cases hij : i = j; · rw [← hij, det3_cyclic, det3_self_right]
    · by_cases hi1j : i + 1 = j; · rw [← hi1j, det3_self_right]
      · exact (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) (hcr (fin5_ne_add i (by decide : (1 :
        Fin 5) ≠ 0))) (hcr hij) (le_trans ((hconv_i i).2 j) (hconv_i i).1)).1
  have hdet : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (vs a) (vs b) (vs c) := fun a b c hcyc =>
    by
    rcases isCyclic5_has_adj a b c hcyc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdet_adj a c
    · rw [det3_cyclic]; exact hdet_adj b a
    · rw [det3_cyclic, det3_cyclic]; exact hdet_adj c b
  have hedge_sq8 : ∀ i : Fin 5, dist (vs i) (vs (i + 1)) ≤ Real.sqrt 8 := fun i => by
    have h := (hedge i).2
    unfold edgeHi5 at h
    split_ifs at h
    · exact le_trans h he_hi
    · exact le_trans h (le_trans he_lo he_hi)
  have hang_eq : ∀ i : Fin 5, poly5Angle vs i = azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) := fun i =>
    by
    exact poly5Angle_eq_azim hd_min vs hnorm hedge hdiag hcr hv_ne0 hconv_i hdet
      hedge_sq8 i
  refine ⟨vs, ⟨hnorm, hedge, hdiag, hdet, fun i => by rw [hang_eq i]; exact (hconv_i i).1⟩,
    hs_edge', ?_⟩
  unfold tauFun tau5 setSum; rw [hFF_card]
  have hFF_range_s : FF = Set.range ds := by rw [hFF_range]; ext y; exact ⟨fun ⟨i, hi⟩ => ⟨i - s, by
    simpa [ds] using hi⟩, fun ⟨i, hi⟩ => ⟨s + i, hi⟩⟩
  have hfinFF : FF.Finite := by rw [hFF_range_s]; exact Set.finite_range ds
  simp only [hfinFF, ↓reduceDIte, show hfinFF.toFinset = Finset.univ.image ds by ext y; simp
    [hFF_range_s]]
  have hds_inj : Function.Injective ds := by
    intro a b h
    change d (s + a) = d (s + b) at h
    rw [hd_eq (s + a), hd_eq (s + b)] at h
    exact add_left_cancel (hv_inj (Prod.mk.inj h).1)
  rw [Finset.sum_image (fun _ _ _ _ h => hds_inj h)]
  have hsum_eq : (∑ i : Fin 5, rhoFun ‖(ds i).1‖ * azimInFan (ds i) E) = ∑ i : Fin 5, rhoV ‖vs i‖ *
    poly5Angle vs i :=
    Finset.sum_congr rfl fun i _ => by
      change rhoFun ‖vs i‖ * azimInFan (ds i) E = _
      rw [(hA i).1, hang_eq i, rho_rho_fun, ← rhoV_eq_rho]
  rw [hsum_eq, sol0V_eq_sol0]; norm_num; ring

/-- Standard 5-gon extraction (`std5` and `pent_diag`), corollary of
`convexLocalFan_card5_to_Poly5G`. -/
theorem convexLocalFan_card5_to_Poly5 {d_min : ℝ} (hd_min : 2.52 ≤ d_min)
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → d_min ≤ dist v w)
    (hedge_in : ∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5 d_min ∧ tauFun V E FF = tau5 v := by
  rcases id hclf with ⟨⟨hfan, x0, hx0D, _, _, _⟩, _⟩
  have hx0_e : {x0.1, x0.2} ∈ E := by
    have hD : ((hypermapOfFan 0 V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
      (finite_dart1_fan hfan).coe_toFinset
    exact (hD ▸ (hx0D : x0 ∈ ((hypermapOfFan 0 V E hfan).darts : Set (V3 × V3))) : x0 ∈ dart1OfFan V
      E)
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hbd0 := hedge_in x0.1 x0.2 hx0_e
  obtain ⟨v, hv, -, htau⟩ := convexLocalFan_card5_to_Poly5G (le_refl 2.52) h252_sq8 hd_min
    hclf hball hcard hdiag_in x0.1 x0.2 hx0_e ⟨hbd0.1, by linarith [hbd0.2]⟩ (fun u w huw _ =>
      hedge_in u w huw)
  exact ⟨v, hv, htau⟩

/-- Prolonged 5-gon extraction (`pent_pro`), placing the prolonged edge `{v0, w0}` at index `0`! -/
theorem convexLocalFan_card5_pro_to_Poly5Pro
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w)
    (v0 w0 : V3) (hpro_mem : {v0, w0} ∈ E)
    (hpro_lo : 2 * h0 ≤ dist v0 w0) (hpro_hi : dist v0 w0 ≤ Real.sqrt 8)
    (hother : ∀ u w : V3, {u, w} ∈ E → {u, w} ≠ ({v0, w0} : Set V3) →
      2 ≤ dist u w ∧ dist u w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5Pro ∧ 2.52 ≤ dist (v 0) (v 1) ∧ tauFun V E FF = tau5 v := by
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsq8_301 : Real.sqrt 8 ≤ 3.01 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.01)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨v, hv, hedge0, htau⟩ := convexLocalFan_card5_to_Poly5G h252_sq8 (le_refl _) (le_refl 2.52)
    hclf hball hcard (fun a b hab ha hb hne => by linarith [hdiag_in a b hab ha hb hne])
    v0 w0 hpro_mem ⟨by linarith, hpro_hi⟩ hother
  refine ⟨v, ⟨hv.1, ?_, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩, ?_, htau⟩
  · intro i
    refine ⟨(hv.2.1 i).1, le_trans (hv.2.1 i).2 ?_⟩
    unfold edgeHi5
    split_ifs
    · exact hsq8_301
    · exact le_refl 2.52
  · have hne : v 0 ≠ v 1 := by
      intro h
      have hlower := (hv.2.1 0).1
      simp only [zero_add] at hlower
      rw [h, dist_self] at hlower
      linarith
    rcases (by rw [← hedge0]; simp : v 0 ∈ ({v0, w0} : Set V3)) with h0 | h0 <;>
      rcases (by rw [← hedge0]; simp : v 1 ∈ ({v0, w0} : Set V3)) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1]; linarith
    · rw [h0, h1, dist_comm]; linarith
    · exact absurd (h0.trans h1.symm) hne

/-! ## 4. Exact 5-gon Triangulation Identities on `Poly5` -/

private lemma poly5G_dih_nn {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ dihTri (v k) (v (k + a)) (v (k + b)) := by
  rw [dihTri_eq_arccos (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k ha)) (poly5G_cross3_pos
    he_hi hd_lo hv (fin5_ne_add k hb))]
  exact Real.arccos_nonneg _

private lemma poly5G_split_123 {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    dihTri (v k) (v (k + 1)) (v (k + 3)) = dihTri (v k) (v (k + 1)) (v (k + 2)) + dihTri (v k) (v (k
      + 2)) (v (k + 3)) :=
  dihTri_add_of_det3_nonneg (by linarith [(hv.1 k).1])
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)))
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)))
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)))
    (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 2 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 3
      (by decide)))
    (by
      have h := hv.2.2.2.2 k
      unfold poly5Angle at h
      linarith [poly5G_dih_nn he_hi hd_lo hv k 3 4 (by decide) (by decide)])

private lemma poly5G_split_234 {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    dihTri (v k) (v (k + 2)) (v (k + 4)) = dihTri (v k) (v (k + 2)) (v (k + 3)) + dihTri (v k) (v (k
      + 3)) (v (k + 4)) :=
  dihTri_add_of_det3_nonneg (by linarith [(hv.1 k).1])
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)))
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)))
    (poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)))
    (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 3 (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 3 4
      (by decide)))
    (by
      have h := hv.2.2.2.2 k
      unfold poly5Angle at h
      linarith [poly5G_dih_nn he_hi hd_lo hv k 1 2 (by decide) (by decide)])

/-- Exact 3-triangle fan split at any vertex `j : Fin 5` on `Poly5 d_min`. -/
theorem poly5G_fan_split {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min) {v : Fin 5 →
  V3} (hv : v ∈ Poly5G e0_hi d_min) (j : Fin 5) :
    tau5 v = tauTri (v (j + 1)) (v j) (v (j + 2)) + tauTri (v j) (v (j + 2)) (v (j + 3)) + tauTri (v
      (j + 4)) (v j) (v (j + 3)) := by
  have ha1 : poly5Angle v (j + 1) = dihTri (v (j + 1)) (v j) (v (j + 2)) := by
    have h := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (j + 1); rwa [fin5_add_of j 1 1 2,
      fin5_add0_of j 1 4, dihTri_sym] at h
  have ha4 : poly5Angle v (j + 4) = dihTri (v (j + 4)) (v j) (v (j + 3)) := by
    have h := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (j + 4); rwa [fin5_add0_of j 4 1,
      fin5_add_of j 4 4 3] at h
  have ha2 : poly5Angle v (j + 2) = dihTri (v (j + 2)) (v (j + 3)) (v j) + dihTri (v (j + 2)) (v j)
    (v (j + 1)) := by
    have hsp := poly5G_split_123 he_hi hd_lo hv (j + 2); rw [fin5_add_of j 2 1 3, fin5_add_of j 2 2
      4, fin5_add0_of j 2 3] at hsp
    have h0 : poly5Angle v (j + 2) = dihTri (v (j + 2)) (v (j + 3)) (v (j + 4)) + dihTri (v (j + 2))
      (v (j + 4)) (v j) + dihTri (v (j + 2)) (v j) (v (j + 1)) := by
      unfold poly5Angle; rw [fin5_add_of j 2 1 3, fin5_add_of j 2 2 4, fin5_add0_of j 2 3,
        fin5_add_of j 2 4 1]
    linarith
  have ha3 : poly5Angle v (j + 3) = dihTri (v (j + 3)) (v (j + 4)) (v j) + dihTri (v (j + 3)) (v j)
    (v (j + 2)) := by
    have hsp := poly5G_split_234 he_hi hd_lo hv (j + 3); rw [fin5_add0_of j 3 2, fin5_add_of j 3 3
      1, fin5_add_of j 3 4 2] at hsp
    have h0 : poly5Angle v (j + 3) = dihTri (v (j + 3)) (v (j + 4)) (v j) + dihTri (v (j + 3)) (v j)
      (v (j + 1)) + dihTri (v (j + 3)) (v (j + 1)) (v (j + 2)) := by
      unfold poly5Angle; rw [fin5_add_of j 3 1 4, fin5_add0_of j 3 2, fin5_add_of j 3 3 1,
        fin5_add_of j 3 4 2]
    linarith
  have ha0 : poly5Angle v j = dihTri (v j) (v (j + 1)) (v (j + 2)) + dihTri (v j) (v (j + 2)) (v (j
    + 3)) + dihTri (v j) (v (j + 3)) (v (j + 4)) := rfl
  have hsum : (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) = rhoV ‖v j‖ * poly5Angle v j + rhoV ‖v (j
    + 1)‖ * poly5Angle v (j + 1) +
      rhoV ‖v (j + 2)‖ * poly5Angle v (j + 2) + rhoV ‖v (j + 3)‖ * poly5Angle v (j + 3) + rhoV ‖v (j
        + 4)‖ * poly5Angle v (j + 4) := by
    fin_cases j <;> simp [Fin.sum_univ_five] <;> ring
  unfold tau5; rw [hsum, ha0, ha1, ha2, ha3, ha4, tauTri_eq_rho_sum, tauTri_eq_rho_sum,
    tauTri_eq_rho_sum,
    dihTri_sym (v j) (v (j + 1)) (v (j + 2)), dihTri_sym (v (j + 2)) (v j) (v (j + 1))]; ring

/-- Exact 1-ear + 4-triangle Lagrange telescoping identity on `Poly5 d_min`. -/
theorem poly5G_ear_quad_lagrange {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min) {v :
  Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) (cDih r1 : ℝ) :
    let Q (a b c : V3) : ℝ := (1 / 2) * tauTri a b c + cDih * (dihTri a b c - dihTri b c a - dihTri
      c a b) + r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
    tau5 v = tauTri (v (i + 1)) (v i) (v (i + 2)) + Q (v (i + 3)) (v (i + 4)) (v (i + 2)) +
      Q (v i) (v (i + 2)) (v (i + 4)) + Q (v (i + 4)) (v i) (v (i + 3)) + Q (v (i + 2)) (v (i + 3))
        (v i) := by
  have hperm : ∀ a b c : V3, tauTri a b c = tauTri b c a := fun a b c => by
    rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum]
    ring
  have hswap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
    rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]
    ring
  have hfan1 := poly5G_fan_split he_hi hd_lo hv i
  have hfan2 : tau5 v = tauTri (v (i + 1)) (v i) (v (i + 2)) + tauTri (v (i + 3)) (v (i + 4)) (v (i
    + 2)) + tauTri (v i) (v (i + 2)) (v (i + 4)) := by
    have h := poly5G_fan_split he_hi hd_lo hv (i + 2)
    rw [fin5_add_of i 2 1 3, fin5_add_of i 2 2 4, fin5_add0_of i 2 3, fin5_add_of i 2 4 1,
        hswap (v (i + 1)) (v (i + 2)) (v i), hswap (v (i + 3)) (v (i + 2)) (v (i + 4)),
        hperm (v (i + 2)) (v (i + 4)) (v i), hperm (v (i + 4)) (v i) (v (i + 2))] at h; rw [h]; ring
  have hd0 := poly5G_split_234 he_hi hd_lo hv i
  have hd2 : dihTri (v (i + 2)) (v (i + 3)) (v i) = dihTri (v (i + 2)) (v (i + 3)) (v (i + 4)) +
    dihTri (v (i + 2)) (v (i + 4)) (v i) := by
    have h := poly5G_split_123 he_hi hd_lo hv (i + 2); rwa [fin5_add_of i 2 1 3, fin5_add_of i 2 2
      4, fin5_add0_of i 2 3] at h
  have hd3 : dihTri (v (i + 3)) (v (i + 4)) (v (i + 2)) = dihTri (v (i + 3)) (v (i + 4)) (v i) +
    dihTri (v (i + 3)) (v i) (v (i + 2)) := by
    have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (i + 3); rw [fin5_add_of i 3 1 4,
      fin5_add_of i 3 4 2] at hpa
    have hsp := poly5G_split_234 he_hi hd_lo hv (i + 3); rw [fin5_add0_of i 3 2, fin5_add_of i 3 3
      1, fin5_add_of i 3 4 2] at hsp
    have h0 : poly5Angle v (i + 3) = dihTri (v (i + 3)) (v (i + 4)) (v i) + dihTri (v (i + 3)) (v i)
      (v (i + 1)) + dihTri (v (i + 3)) (v (i + 1)) (v (i + 2)) := by
      unfold poly5Angle; rw [fin5_add_of i 3 1 4, fin5_add0_of i 3 2, fin5_add_of i 3 3 1,
        fin5_add_of i 3 4 2]
    linarith
  have hd4 : dihTri (v (i + 4)) (v i) (v (i + 3)) = dihTri (v (i + 4)) (v i) (v (i + 2)) + dihTri (v
    (i + 4)) (v (i + 2)) (v (i + 3)) := by
    have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (i + 4); rw [fin5_add0_of i 4 1,
      fin5_add_of i 4 4 3] at hpa
    have hsp := poly5G_split_123 he_hi hd_lo hv (i + 4); rw [fin5_add0_of i 4 1, fin5_add_of i 4 2
      1, fin5_add_of i 4 3 2] at hsp
    have h0 : poly5Angle v (i + 4) = dihTri (v (i + 4)) (v i) (v (i + 1)) + dihTri (v (i + 4)) (v (i
      + 1)) (v (i + 2)) + dihTri (v (i + 4)) (v (i + 2)) (v (i + 3)) := by
      unfold poly5Angle; rw [fin5_add0_of i 4 1, fin5_add_of i 4 2 1, fin5_add_of i 4 3 2,
        fin5_add_of i 4 4 3]
    linarith
  dsimp only; linear_combination (1 / 2) * hfan1 + (1 / 2) * hfan2 + (1 / 2) * hperm (v i) (v (i +
    2)) (v (i + 3)) - cDih * hd0 - cDih * hd2 - cDih * hd3 - cDih * hd4

theorem poly5_fan_split {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (j : Fin 5) :
    tau5 v = tauTri (v (j + 1)) (v j) (v (j + 2)) + tauTri (v j) (v (j + 2)) (v (j + 3)) + tauTri (v
      (j + 4)) (v j) (v (j + 3)) :=
  poly5G_fan_split (by norm_num) hd_lo hv j

theorem poly5_ear_quad_lagrange {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (i : Fin 5) (cDih r1 : ℝ) :
    let Q (a b c : V3) : ℝ :=
      (1 / 2) * tauTri a b c + cDih * (dihTri a b c - dihTri b c a - dihTri c a b) + r1 * (2 * ‖a‖ -
        ‖b‖ - ‖c‖)
    tau5 v = tauTri (v (i + 1)) (v i) (v (i + 2)) + Q (v (i + 3)) (v (i + 4)) (v (i + 2)) +
      Q (v i) (v (i + 2)) (v (i + 4)) + Q (v (i + 4)) (v i) (v (i + 3)) + Q (v (i + 2)) (v (i + 3))
        (v i) :=
  poly5G_ear_quad_lagrange (by norm_num) hd_lo hv i cDih r1

end Kepler.Text.Local.PentHexDirect
