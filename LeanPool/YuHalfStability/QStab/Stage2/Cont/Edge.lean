/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Scalar
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Section 10.3: the calibrated edge comparison (Lemma 10.8)

Contracts and proofs for `(M)` Section 10.3 (`refs/M/qstability_below_one_v6.txt`, l. 3456–3513):
* `phi_sub_mul_wFun_le`: the 1-D concavity inequality `(φ(z_+) - φ(z_-)) w(z_-) w(z_+) ≤ z_+ - z_-`
  for `-1 < z_- ≤ z_+ < 1`, obtained by integrating `φ' = 1/w^2 ≤ 1/L^2` against the secant line `L`
  of the concave function `w = 1/F'` (Lemma 10.4).
* `edge_comparison`: the inverse-free statement of `(M)` Lemma 10.8 (l. 3457–3460): if
  `z_-, z_+ ∈ (-1, 1)` and `x_0 ∈ [0, 1)` satisfies `F(x_0) = |F(z_+) - F(z_-)| / 2`, then
  `x_0 φ(x_0) ≤ (z_+ - z_-)(φ(z_+) - φ(z_-)) / 4`.
* `edge_tangent_ineq`: combining Lemma 10.8 (`edge_comparison`) with Lemma 10.9 (`tangent`:
  `Γ(ρ, y) ≥ 0` on `[0, 1)`) and Lemma 10.5 (`Φ ≥ 0`) yields
  `((F(z_+) - F(z_-))/2)^2 + Φ̂(ρ, ((F(z_+) - F(z_-))/2)^2) ≤ (z_+ - z_-)(φ(z_+) - φ(z_-)) / 4`
  (proved here without `sorry` from `edge_comparison` and `exists_F_eq_half_gap`).
* `secD_F_sq_add_PhiHat_le`: the pointwise cube edge inequality (`(M)` (10.5) + (10.6), l. 3464,
  3616): `(∂_i F(u))^2 + Φ̂(ρ, (∂_i F(u))^2) ≤ ∂_i u ∂_i φ(u)` (proved here without `sorry`).
-/

@[expose] public section

namespace QStab.Cont

open Set Filter Real Topology

/-! ## Private helpers for `wFun` and 1-D monotonicity -/

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hpos x (interior_subset hx))

private theorem wFun_pos {x : ℝ} (hx : |x| < 1) : 0 < wFun x :=
  div_pos one_pos (dF_pos hx)

private theorem wFun_even (x : ℝ) : wFun (-x) = wFun x := by
  unfold wFun
  rw [dF_even]

private theorem dphi_eq_inv_wFun_sq {x : ℝ} (hx : |x| < 1) : dphi x = 1 / wFun x ^ 2 := by
  unfold wFun dF
  rw [div_pow, one_pow, one_div_one_div, Real.sq_sqrt (dphi_pos hx).le]

private theorem dphi_mul_wFun {x : ℝ} (hx : |x| < 1) : dphi x * wFun x = 1 / wFun x := by
  have hw : wFun x ≠ 0 := (wFun_pos hx).ne'
  rw [dphi_eq_inv_wFun_sq hx]
  field_simp

/-- Since `wFun` is even and concave on `(-1, 1)`, `wFun y ≤ wFun x` whenever `|x| ≤ y < 1`. -/
private theorem wFun_le_of_abs_le {x y : ℝ} (hy : y < 1) (hxy : |x| ≤ y) :
    wFun y ≤ wFun x := by
  have hy0 : 0 ≤ y := (abs_nonneg x).trans hxy
  rcases hy0.eq_or_lt with rfl | hy_pos
  · have hx0 : x = 0 := abs_nonpos_iff.mp hxy
    subst hx0
    exact le_rfl
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hxy
    set a := (y - x) / (2 * y)
    set b := (y + x) / (2 * y)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hcomb : a * (-y) + b * y = x := by simp only [a, b]; field_simp; ring
    have hny_mem : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hy⟩
    have hconc := wFun_concaveOn.2 hny_mem hy_mem ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [hcomb, wFun_even] at hconc
    have hsum : a * wFun y + b * wFun y = wFun y := by
      calc a * wFun y + b * wFun y = (a + b) * wFun y := by ring
        _ = wFun y := by rw [hab, one_mul]
    linarith only [hconc, hsum]

/-- Key 1-D consequence of the concavity of `w = 1/F'` (Lemma 10.4): for `-1 < z_- ≤ z_+ < 1`,
`(φ(z_+) - φ(z_-)) w(z_-) w(z_+) ≤ z_+ - z_-`. -/
theorem phi_sub_mul_wFun_le {zm zp : ℝ} (hzm : -1 < zm) (hle : zm ≤ zp) (hzp : zp < 1) :
    (phi zp - phi zm) * wFun zm * wFun zp ≤ zp - zm := by
  rcases hle.eq_or_lt with rfl | hlt
  · linarith
  have hzm_abs : |zm| < 1 := abs_lt.mpr ⟨hzm, hlt.trans hzp⟩
  have hzp_abs : |zp| < 1 := abs_lt.mpr ⟨hzm.trans hlt, hzp⟩
  have hwzm : 0 < wFun zm := wFun_pos hzm_abs
  have hwzp : 0 < wFun zp := wFun_pos hzp_abs
  have hdiff_pos : 0 < zp - zm := sub_pos.mpr hlt
  have hdiff_ne : zp - zm ≠ 0 := hdiff_pos.ne'
  set c := (wFun zp - wFun zm) / (zp - zm)
  set L : ℝ → ℝ := fun x => wFun zm + c * (x - zm)
  set G : ℝ → ℝ := fun x => (x - zm) / (wFun zm * L x) - (phi x - phi zm)
  have hL_props : ∀ x ∈ Icc zm zp, 0 < L x ∧ L x ≤ wFun x := by
    intro x hx
    set a := (zp - x) / (zp - zm)
    set b := (x - zm) / (zp - zm)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) hdiff_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) hdiff_pos.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hcomb : a * zm + b * zp = x := by simp only [a, b]; field_simp; ring
    have hL_eq : a * wFun zm + b * wFun zp = L x := by
      simp only [a, b, L, c]
      field_simp
      ring
    have hconc := wFun_concaveOn.2 ⟨hzm, hlt.trans hzp⟩ ⟨hzm.trans hlt, hzp⟩ ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [hcomb, hL_eq] at hconc
    have hL_pos : 0 < L x := by
      rw [← hL_eq]
      rcases le_total a (1 / 2) with ha2 | ha2
      · have hb2 : 1 / 2 ≤ b := by linarith
        nlinarith
      · nlinarith
    exact ⟨hL_pos, hconc⟩
  have hdG : ∀ x ∈ Icc zm zp, HasDerivAt G (1 / L x ^ 2 - dphi x) x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hL_pos : 0 < L x := (hL_props x hx).1
    have hd1 : HasDerivAt (fun y => y - zm) 1 x := (hasDerivAt_id x).sub_const zm
    have hdL : HasDerivAt L (c * 1) x := (hd1.const_mul c).const_add (wFun zm)
    have hdwL : HasDerivAt (fun y => wFun zm * L y) (wFun zm * (c * 1)) x :=
      hdL.const_mul (wFun zm)
    have hd_quot := hd1.div hdwL (mul_ne_zero hwzm.ne' hL_pos.ne')
    have hquot_eq : (1 * (wFun zm * L x) - (x - zm) * (wFun zm * (c * 1))) /
        (wFun zm * L x) ^ 2 = 1 / L x ^ 2 := by
      have hwzm_ne : wFun zm ≠ 0 := hwzm.ne'
      have hLx_ne : L x ≠ 0 := hL_pos.ne'
      have hnum : 1 * (wFun zm * L x) - (x - zm) * (wFun zm * (c * 1)) = wFun zm ^ 2 := by
        simp only [L]
        ring
      rw [hnum]
      field_simp
    rw [hquot_eq] at hd_quot
    exact hd_quot.sub ((hasDerivAt_phi hx_abs).sub_const (phi zm))
  have hG_deriv_nn : ∀ x ∈ Icc zm zp, 0 ≤ 1 / L x ^ 2 - dphi x := by
    intro x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hL_pos, hL_le⟩ := hL_props x hx
    rw [dphi_eq_inv_wFun_sq hx_abs, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hL_pos.le hL_le 2)
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hdG hG_deriv_nn
  have hle_G : G zm ≤ G zp := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  have hG_zm : G zm = 0 := by simp [G]
  have hL_zp : L zp = wFun zp := by
    simp only [L, c]
    rw [div_mul_cancel₀ _ hdiff_ne]
    ring
  have hG_zp : G zp = (zp - zm) / (wFun zm * wFun zp) - (phi zp - phi zm) := by
    simp only [G, hL_zp]
  rw [hG_zm, hG_zp, sub_nonneg, le_div_iff₀ (mul_pos hwzm hwzp)] at hle_G
  linarith only [hle_G]

/-! ## Local inverse `Finv` of `F` on `(-1, 1)` and proof of `edge_comparison` -/

private noncomputable def Finv (v : ℝ) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v then Classical.choose h else 0

private theorem Finv_spec {v : ℝ} (h : ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v) :
    Finv v ∈ Ioo (-1 : ℝ) 1 ∧ F (Finv v) = v := by
  unfold Finv
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem Finv_F {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : Finv (F x) = x := by
  obtain ⟨hy, hFy⟩ := Finv_spec ⟨x, hx, rfl⟩
  exact F_strictMonoOn.injOn hy hx hFy

private theorem continuousOn_F_Icc {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) : ContinuousOn F (Icc a b) := by
  intro z hz
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith [ha.1, hz.1], by linarith [hb.2, hz.2]⟩
  exact (hasDerivAt_F hz_abs).continuousAt.continuousWithinAt

private theorem exists_F_eq_of_mem_Icc {a b v : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hb : b ∈ Ioo (-1 : ℝ) 1) (hab : a ≤ b) (hv : v ∈ Icc (F a) (F b)) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, F x = v := by
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc hab (continuousOn_F_Icc ha hb) hv
  exact ⟨x, ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩, hFx⟩

private theorem eventually_F_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ v in 𝓝 (F x₀), F (Finv v) = v := by
  set a := (-1 + x₀) / 2 with ha_def
  set b := (x₀ + 1) / 2 with hb_def
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, ha_def], by linarith [hx₀.2, ha_def]⟩
  have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, hb_def], by linarith [hx₀.2, hb_def]⟩
  have hax : a < x₀ := by linarith [hx₀.1, ha_def]
  have hxb : x₀ < b := by linarith [hx₀.2, hb_def]
  have hFa : F a < F x₀ := F_strictMonoOn ha hx₀ hax
  have hFb : F x₀ < F b := F_strictMonoOn hx₀ hb hxb
  filter_upwards [Ioo_mem_nhds hFa hFb] with v hv
  exact (Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le, hv.2.le⟩)).2

private theorem continuousAt_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt Finv (F x₀) := by
  change Tendsto Finv (𝓝 (F x₀)) (𝓝 (Finv (F x₀)))
  rw [Finv_F hx₀]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · set a := max l ((-1 + x₀) / 2) with ha_def
    set b := (x₀ + 1) / 2 with hb_def
    have ha : a ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_lt_of_le (by linarith [hx₀.1]) (le_max_right _ _), ?_⟩
      exact max_lt (hl.trans hx₀.2) (by linarith [hx₀.2])
    have hb : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, hb_def], by linarith [hx₀.2, hb_def]⟩
    have hax : a < x₀ := max_lt hl (by linarith [hx₀.1])
    have hxb : x₀ < b := by linarith [hx₀.2, hb_def]
    filter_upwards [Ioo_mem_nhds (F_strictMonoOn ha hx₀ hax) (F_strictMonoOn hx₀ hb hxb)] with v hv
    obtain ⟨hmem, hFv⟩ := Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le,
      hv.2.le⟩)
    have ha_lt : a < Finv v := by
      rw [← F_strictMonoOn.lt_iff_lt ha hmem, hFv]
      exact hv.1
    exact (le_max_left _ _).trans_lt ha_lt
  · set a := (-1 + x₀) / 2 with ha_def
    set b := min u ((x₀ + 1) / 2) with hb_def
    have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx₀.1, ha_def], by linarith [hx₀.2, ha_def]⟩
    have hb : b ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_min (hx₀.1.trans hu) (by linarith [hx₀.1]), ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hx₀.2])
    have hax : a < x₀ := by linarith [hx₀.1, ha_def]
    have hxb : x₀ < b := lt_min hu (by linarith [hx₀.2])
    filter_upwards [Ioo_mem_nhds (F_strictMonoOn ha hx₀ hax) (F_strictMonoOn hx₀ hb hxb)] with v hv
    obtain ⟨hmem, hFv⟩ := Finv_spec (exists_F_eq_of_mem_Icc ha hb (hax.trans hxb).le ⟨hv.1.le,
      hv.2.le⟩)
    have hb_gt : Finv v < b := by
      rw [← F_strictMonoOn.lt_iff_lt hmem hb, hFv]
      exact hv.2
    exact hb_gt.trans_le (min_le_left _ _)

private theorem hasDerivAt_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Finv (wFun x₀) (F x₀) := by
  have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
  have hdF : HasDerivAt F (dF x₀) (Finv (F x₀)) := by
    rw [Finv_F hx₀]
    exact hasDerivAt_F hx₀_abs
  have h := hdF.of_local_left_inverse (continuousAt_Finv hx₀) (dF_pos hx₀_abs).ne'
    (eventually_F_Finv hx₀)
  rwa [← one_div] at h

private theorem hasDerivAt_phi_Finv {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun v => phi (Finv v)) (1 / wFun x₀) (F x₀) := by
  have hx₀_abs : |x₀| < 1 := abs_lt.mpr hx₀
  have hphi : HasDerivAt phi (dphi x₀) (Finv (F x₀)) := by
    rw [Finv_F hx₀]
    exact hasDerivAt_phi hx₀_abs
  have h := hphi.comp (F x₀) (hasDerivAt_Finv hx₀)
  rwa [dphi_mul_wFun hx₀_abs] at h

private theorem edge_comparison_of_le_of_sum_nonneg {zm zp x0 : ℝ}
    (hzm : -1 < zm) (hle : zm ≤ zp) (hzp : zp < 1) (hsum : 0 ≤ zm + zp)
    (hx0 : x0 ∈ Ico (0 : ℝ) 1) (hF : F x0 = (F zp - F zm) / 2) :
    x0 * phi x0 ≤ (zp - zm) * (phi zp - phi zm) / 4 := by
  have hzm_oo : zm ∈ Ioo (-1 : ℝ) 1 := ⟨hzm, hle.trans_lt hzp⟩
  have hzp_oo : zp ∈ Ioo (-1 : ℝ) 1 := ⟨hzm.trans_le hle, hzp⟩
  have hnzp_oo : -zp ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hx0_oo : x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.1], hx0.2⟩
  have hnx0_oo : -x0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
  have hzp_abs : |zp| < 1 := abs_lt.mpr hzp_oo
  have hx0_abs : |x0| < 1 := abs_lt.mpr hx0_oo
  have hF_le : F zm ≤ F zp := (F_strictMonoOn.le_iff_le hzm_oo hzp_oo).mpr hle
  have hF_nzp_le_zm : F (-zp) ≤ F zm :=
    (F_strictMonoOn.le_iff_le hnzp_oo hzm_oo).mpr (by linarith)
  have hF_nzp : F (-zp) = -F zp := F_odd hzp_abs
  have hF_nx0 : F (-x0) = -F x0 := F_odd hx0_abs
  set a := F x0 with ha_def
  set m0 := (F zp + F zm) / 2 with hm0_def
  have ha_nn : 0 ≤ a := F_nonneg hx0
  have hm0_nn : 0 ≤ m0 := by linarith only [hF_nzp_le_zm, hF_nzp, hm0_def]
  have ha_le_Fzp : a ≤ F zp := by linarith only [hF, hF_nzp_le_zm, hF_nzp]
  -- For m ∈ [0, m0], both m + a and m - a lie in [F(-zp), F(zp)]
  have hm_props : ∀ m ∈ Icc 0 m0,
      ∃ z_m ∈ Ioo (-1 : ℝ) 1, ∃ z_p ∈ Ioo (-1 : ℝ) 1,
        Finv (m - a) = z_m ∧ Finv (m + a) = z_p ∧
        F z_m = m - a ∧ F z_p = m + a ∧ z_m ≤ z_p ∧ |z_m| ≤ z_p := by
    intro m hm
    have hma_mem : m - a ∈ Icc (F (-zp)) (F zp) := by
      refine ⟨?_, ?_⟩
      · linarith only [hm.1, ha_le_Fzp, hF_nzp]
      · linarith only [hm.2, hF, hF_le, hm0_def]
    have hpa_mem : m + a ∈ Icc (F (-zp)) (F zp) := by
      refine ⟨?_, ?_⟩
      · linarith only [hm.1, ha_nn, ha_le_Fzp, hF_nzp]
      · linarith only [hm.2, hF, hm0_def]
    obtain ⟨z_m, hzm_m, hFzm_m⟩ :=
      exists_F_eq_of_mem_Icc hnzp_oo hzp_oo (by linarith) hma_mem
    obtain ⟨z_p, hzp_m, hFzp_m⟩ :=
      exists_F_eq_of_mem_Icc hnzp_oo hzp_oo (by linarith) hpa_mem
    have hFinv_m : Finv (m - a) = z_m := by rw [← hFzm_m, Finv_F hzm_m]
    have hFinv_p : Finv (m + a) = z_p := by rw [← hFzp_m, Finv_F hzp_m]
    have hle_mp : z_m ≤ z_p := by
      rw [← F_strictMonoOn.le_iff_le hzm_m hzp_m, hFzm_m, hFzp_m]
      linarith only [ha_nn]
    have hnzp_m : -z_p ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hzp_m.2], by linarith [hzp_m.1]⟩
    have hle_neg : -z_p ≤ z_m := by
      rw [← F_strictMonoOn.le_iff_le hnzp_m hzm_m, F_odd (abs_lt.mpr hzp_m), hFzp_m, hFzm_m]
      linarith only [hm.1]
    exact ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, hFzm_m, hFzp_m, hle_mp,
      abs_le.mpr ⟨hle_neg, hle_mp⟩⟩
  set Ψ : ℝ → ℝ := fun m =>
    (Finv (m + a) - Finv (m - a)) * (phi (Finv (m + a)) - phi (Finv (m - a)))
  set Ψ' : ℝ → ℝ := fun m =>
    (wFun (Finv (m + a)) - wFun (Finv (m - a))) * (phi (Finv (m + a)) - phi (Finv (m - a))) +
      (Finv (m + a) - Finv (m - a)) * (1 / wFun (Finv (m + a)) - 1 / wFun (Finv (m - a)))
  have hdΨ : ∀ m ∈ Icc 0 m0, HasDerivAt Ψ (Ψ' m) m := by
    intro m hm
    obtain ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, hFzm_m, hFzp_m, _, _⟩ := hm_props m hm
    have hdm : HasDerivAt (fun t => t - a) 1 m := (hasDerivAt_id m).sub_const a
    have hdp : HasDerivAt (fun t => t + a) 1 m := (hasDerivAt_id m).add_const a
    have hdFinv_m : HasDerivAt (fun t => Finv (t - a)) (wFun (Finv (m - a))) m := by
      have h1 : HasDerivAt Finv (wFun z_m) (m - a) := by
        rw [← hFzm_m]; exact hasDerivAt_Finv hzm_m
      have h2 := h1.comp m hdm
      rwa [mul_one, ← hFinv_m] at h2
    have hdFinv_p : HasDerivAt (fun t => Finv (t + a)) (wFun (Finv (m + a))) m := by
      have h1 : HasDerivAt Finv (wFun z_p) (m + a) := by
        rw [← hFzp_m]; exact hasDerivAt_Finv hzp_m
      have h2 := h1.comp m hdp
      rwa [mul_one, ← hFinv_p] at h2
    have hdphi_m : HasDerivAt (fun t => phi (Finv (t - a))) (1 / wFun (Finv (m - a))) m := by
      have h1 : HasDerivAt (fun v => phi (Finv v)) (1 / wFun z_m) (m - a) := by
        rw [← hFzm_m]; exact hasDerivAt_phi_Finv hzm_m
      have h2 := h1.comp m hdm
      rwa [mul_one, ← hFinv_m] at h2
    have hdphi_p : HasDerivAt (fun t => phi (Finv (t + a))) (1 / wFun (Finv (m + a))) m := by
      have h1 : HasDerivAt (fun v => phi (Finv v)) (1 / wFun z_p) (m + a) := by
        rw [← hFzp_m]; exact hasDerivAt_phi_Finv hzp_m
      have h2 := h1.comp m hdp
      rwa [mul_one, ← hFinv_p] at h2
    exact (hdFinv_p.sub hdFinv_m).mul (hdphi_p.sub hdphi_m)
  have hΨ'_nn : ∀ m ∈ Icc 0 m0, 0 ≤ Ψ' m := by
    intro m hm
    obtain ⟨z_m, hzm_m, z_p, hzp_m, hFinv_m, hFinv_p, _, _, hle_mp, habs_le⟩ := hm_props m hm
    simp only [Ψ', hFinv_m, hFinv_p]
    have hw_m : 0 < wFun z_m := wFun_pos (abs_lt.mpr hzm_m)
    have hw_p : 0 < wFun z_p := wFun_pos (abs_lt.mpr hzp_m)
    have hw_le : wFun z_p ≤ wFun z_m := wFun_le_of_abs_le hzp_m.2 habs_le
    have hphi_le := phi_sub_mul_wFun_le hzm_m.1 hle_mp hzp_m.2
    have hid : (wFun z_p - wFun z_m) * (phi z_p - phi z_m) +
        (z_p - z_m) * (1 / wFun z_p - 1 / wFun z_m) =
        (wFun z_m - wFun z_p) / (wFun z_m * wFun z_p) *
          ((z_p - z_m) - (phi z_p - phi z_m) * wFun z_m * wFun z_p) := by
      have h1 : wFun z_m ≠ 0 := hw_m.ne'
      have h2 : wFun z_p ≠ 0 := hw_p.ne'
      field_simp
      ring
    rw [hid]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hw_le) (mul_pos hw_m hw_p).le)
      (sub_nonneg.mpr hphi_le)
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hdΨ hΨ'_nn
  have hle_Ψ : Ψ 0 ≤ Ψ m0 := hmono (left_mem_Icc.mpr hm0_nn) (right_mem_Icc.mpr hm0_nn) hm0_nn
  have hΨ0 : Ψ 0 = 4 * (x0 * phi x0) := by
    have h1 : (0 : ℝ) + a = F x0 := zero_add (F x0)
    have h2 : (0 : ℝ) - a = F (-x0) := by rw [zero_sub, hF_nx0]
    simp only [Ψ, h1, h2, Finv_F hx0_oo, Finv_F hnx0_oo, phi_odd]
    ring
  have hΨm0 : Ψ m0 = (zp - zm) * (phi zp - phi zm) := by
    have h1 : m0 + a = F zp := by simp only [m0, a, hF]; ring
    have h2 : m0 - a = F zm := by simp only [m0, a, hF]; ring
    simp only [Ψ, h1, h2, Finv_F hzp_oo, Finv_F hzm_oo]
  linarith only [hle_Ψ, hΨ0, hΨm0]

/-- `(M)` Lemma 10.8 (l. 3457–3460), inverse-free form: for `z_-, z_+ ∈ (-1, 1)` and `x_0 ∈ [0, 1)`
with `F(x_0) = |F(z_+) - F(z_-)| / 2`,
`x_0 φ(x_0) ≤ (z_+ - z_-) (φ(z_+) - φ(z_-)) / 4`. -/
theorem edge_comparison {zm zp x0 : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1)
    (hx0 : x0 ∈ Ico (0 : ℝ) 1) (hF : F x0 = |F zp - F zm| / 2) :
    x0 * phi x0 ≤ (zp - zm) * (phi zp - phi zm) / 4 := by
  -- Step 1: WLOG zm ≤ zp by swapping zm and zp
  suffices h_ord : ∀ u v : ℝ, |u| < 1 → |v| < 1 → u ≤ v →
      F x0 = (F v - F u) / 2 → x0 * phi x0 ≤ (v - u) * (phi v - phi u) / 4 by
    rcases le_total zm zp with hle | hle
    · have hF_le : F zm ≤ F zp :=
        (F_strictMonoOn.le_iff_le (abs_lt.mp hzm) (abs_lt.mp hzp)).mpr hle
      rw [abs_of_nonneg (sub_nonneg.mpr hF_le)] at hF
      exact h_ord zm zp hzm hzp hle hF
    · have hF_le : F zp ≤ F zm :=
        (F_strictMonoOn.le_iff_le (abs_lt.mp hzp) (abs_lt.mp hzm)).mpr hle
      have hF' : F x0 = (F zm - F zp) / 2 := by
        rw [hF, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hF_le)]
      have h := h_ord zp zm hzp hzm hle hF'
      linarith
  intro u v hu hv huv hFuv
  -- Step 2: WLOG 0 ≤ u + v by replacing (u, v) with (-v, -u)
  rcases le_or_gt 0 (u + v) with hsum | hsum
  · exact edge_comparison_of_le_of_sum_nonneg (abs_lt.mp hu).1 huv (abs_lt.mp hv).2 hsum hx0 hFuv
  · have hnv : |-v| < 1 := by rwa [abs_neg]
    have hnu : |-u| < 1 := by rwa [abs_neg]
    have hF_neg : F x0 = (F (-u) - F (-v)) / 2 := by
      rw [F_odd hu, F_odd hv, hFuv]
      ring
    have h := edge_comparison_of_le_of_sum_nonneg (abs_lt.mp hnv).1 (neg_le_neg huv)
      (abs_lt.mp hnu).2 (by linarith) hx0 hF_neg
    rw [phi_odd, phi_odd] at h
    linarith

/-- Combining Lemma 10.8 (`edge_comparison`) with Lemma 10.9 (`tangent : ∀ y ∈ [0, 1), 0 ≤ Γ(ρ,
y)`):
for all `z_-, z_+ ∈ (-1, 1)`,
`((F(z_+) - F(z_-)) / 2)^2 + Φ̂(ρ, ((F(z_+) - F(z_-)) / 2)^2) ≤ (z_+ - z_-) (φ(z_+) - φ(z_-)) / 4`.
-/
theorem edge_tangent_ineq {ρ zm zp : ℝ} (hzm : |zm| < 1) (hzp : |zp| < 1)
    (htan : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y) :
    ((F zp - F zm) / 2) ^ 2 + PhiHat ρ (((F zp - F zm) / 2) ^ 2) ≤
      (zp - zm) * (phi zp - phi zm) / 4 := by
  obtain ⟨x0, hx0, hFx0⟩ := exists_F_eq_half_gap hzm hzp
  have hedge := edge_comparison hzm hzp hx0 hFx0
  have hphihat := PhiHat_F_sq_le_PhiF hx0 (htan x0 hx0)
  have hsq : F x0 ^ 2 = ((F zp - F zm) / 2) ^ 2 := by
    rw [hFx0, div_pow, div_pow, sq_abs]
  unfold PhiF at hphihat
  rw [hsq] at hphihat
  linarith

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Pointwise cube calibrated edge inequality (`(M)` (10.5) combined with (10.6), l. 3464, 3616):
if `|u(x)| < 1` for all `x` and `Γ(ρ, y) ≥ 0` on `[0, 1)`, then for every coordinate `i` and point
`x`,
`(∂_i F(u)(x))^2 + Φ̂(ρ, (∂_i F(u)(x))^2) ≤ ∂_i u(x) ∂_i φ(u)(x)`. -/
theorem secD_F_sq_add_PhiHat_le {ρ : ℝ} {u : (ι → Bool) → ℝ} (hu : ∀ x, |u x| < 1)
    (htan : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ Gamma ρ y) (i : ι) (x : ι → Bool) :
    secD i (fun y => F (u y)) x ^ 2 + PhiHat ρ (secD i (fun y => F (u y)) x ^ 2) ≤
      secD i u x * secD i (fun y => phi (u y)) x := by
  have h := edge_tangent_ineq (hu (Function.update x i false)) (hu (Function.update x i true)) htan
  unfold secD
  have h1 : (u (Function.update x i true) - u (Function.update x i false)) / 2 *
      ((phi (u (Function.update x i true)) - phi (u (Function.update x i false))) / 2) =
      (u (Function.update x i true) - u (Function.update x i false)) *
        (phi (u (Function.update x i true)) - phi (u (Function.update x i false))) / 4 := by ring
  linarith

end Cube

end QStab.Cont
