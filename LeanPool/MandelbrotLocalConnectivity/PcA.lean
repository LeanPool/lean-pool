/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEC

/-! # Empty interior of the filled Julia set, I: a coefficient on a disk is not trivial

Paper proof: `notes-review/PartB-proof-2.md`, Lemma 3, step 6 (in a form that does not need `k(W)
= W`).
`no_corr`: let `W` be a bounded open set that contains the closed disk `D` of centre `a` and
radius `ρ`. A quasiconformal homeomorphism `k` of the plane with `k = id` on the boundary of `W`
cannot have the coefficient `1/4` on `D` and `0` on `W ∖ D`.
Proof. The map `A(z) = z + conj(z - a)/4` on `D`, `A(z) = z + ρ²/(4(z - a))` outside, is
bilipschitz with the same coefficient. So `g = A ∘ k⁻¹` is holomorphic and injective on `k(W)`. On
the boundary of `k(W)` it is `J(w) = w + ρ²/(4(w - a))`, so `g = J` on `k(W)` by the maximum
principle. But `A` takes the value `a + ρ` in `D`, and `J` takes it only at its critical point `a
+ ρ/2`: contradiction.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Pc
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.TnE NoWanderingDomains

variable {a : ℂ} {ρ : ℝ}

/-- the displacement: `conj u / 4` in the disk of radius `ρ`, `ρ² / (4 u)` outside -/
def dis (ρ : ℝ) (u : ℂ) : ℂ := by
  classical exact if ‖u‖ ≤ ρ then conj u / 4 else (ρ : ℂ) ^ 2 / u / 4

lemma dis_in {u : ℂ} (h : ‖u‖ ≤ ρ) : dis ρ u = conj u / 4 := by simp [dis, h]
lemma dis_out {u : ℂ} (h : ρ < ‖u‖) : dis ρ u = (ρ : ℂ) ^ 2 / u / 4 := by simp [dis, not_le.2 h]

lemma refl_le (hρ : 0 < ρ) {u v : ℂ} (hu : ‖u‖ ≤ ρ) (hv : ρ < ‖v‖) :
    ‖conj u - (ρ : ℂ) ^ 2 / v‖ ≤ ‖u - v‖ :=
  by
  have hv0 : 0 < ‖v‖ := hρ.trans hv
  have hv1 : v ≠ 0 := norm_pos_iff.1 hv0
  have e : conj u - (ρ : ℂ) ^ 2 / v = (conj u * v - (ρ : ℂ) ^ 2) / v := by field_simp
  rw [e, norm_div, div_le_iff₀ hv0]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have n : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : ‖u‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h2 : ρ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hρ.le hv.le 2
  have h3 :
    ‖conj u * v - (ρ : ℂ) ^ 2‖ ^ 2 =
      ρ ^ 2 * ‖u - v‖ ^ 2 + (‖u‖ ^ 2 - ρ ^ 2) * (‖v‖ ^ 2 - ρ ^ 2) :=
    by
    rw [show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [n, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im];
    ring
  rw [h3, mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h2) (sq_nonneg ‖u - v‖)]

lemma dis_lip (hρ : 0 < ρ) (u v : ℂ) : ‖dis ρ u - dis ρ v‖ ≤ 1 / 4 * ‖u - v‖ :=
  by
  have n4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rcases le_or_gt ‖u‖ ρ with hu | hu <;> rcases le_or_gt ‖v‖ ρ with hv | hv
  · rw [dis_in hu, dis_in hv, ← sub_div, ← map_sub, norm_div, RCLike.norm_conj, n4];
    linarith
  · rw [dis_in hu, dis_out hv, ← sub_div, norm_div, n4]; linarith [refl_le hρ hu hv]
  · rw [dis_out hu, dis_in hv, ← sub_div, norm_div, n4, norm_sub_rev, norm_sub_rev u];
    linarith [refl_le hρ hv hu]
  · have hu0 := hρ.trans hu; have hv0 := hρ.trans hv
    have hu1 : u ≠ 0 := norm_pos_iff.1 hu0; have hv1 : v ≠ 0 := norm_pos_iff.1 hv0
    have e : (ρ : ℂ) ^ 2 / u - (ρ : ℂ) ^ 2 / v = (ρ : ℂ) ^ 2 * (v - u) / (u * v) := by
      field_simp
    rw [dis_out hu, dis_out hv, ← sub_div, norm_div, n4, e, norm_div, norm_mul, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_sub_rev v]
    have h1 : ρ ^ 2 * ‖u - v‖ / (‖u‖ * ‖v‖) ≤ ‖u - v‖ :=
      by
      rw [div_le_iff₀ (by positivity)]
      have : ρ ^ 2 ≤ ‖u‖ * ‖v‖ := by rw [sq]; exact mul_le_mul hu.le hv.le hρ.le hu0.le
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (u - v))]
    linarith

/-- the explicit map with coefficient `1/4` on the disk -/
def A (a : ℂ) (ρ : ℝ) (z : ℂ) : ℂ := z + dis ρ (z - a)

lemma A_up (hρ : 0 < ρ) (z w : ℂ) : ‖A a ρ z - A a ρ w‖ ≤ 5 / 4 * ‖z - w‖ := by
  have h1 := dis_lip hρ (z - a) (w - a)
  rw [sub_sub_sub_cancel_right] at h1
  calc _ = ‖(z - w) + (dis ρ (z - a) - dis ρ (w - a))‖ := by unfold A; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

lemma A_low (hρ : 0 < ρ) (z w : ℂ) : 3 / 4 * ‖z - w‖ ≤ ‖A a ρ z - A a ρ w‖ := by
  have h1 := dis_lip hρ (z - a) (w - a)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := norm_sub_le (A a ρ z - A a ρ w) (dis ρ (z - a) - dis ρ (w - a))
  rw [show A a ρ z - A a ρ w - (dis ρ (z - a) - dis ρ (w - a)) = z - w by unfold A; ring] at h2
  linarith

lemma A_inj (hρ : 0 < ρ) : Function.Injective (A a ρ) := fun z w h => by
  have h1 := A_low (a := a) hρ z w
  rw [h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

lemma A_cont (hρ : 0 < ρ) : Continuous (A a ρ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨5 / 4, by norm_num⟩) fun z w => by
      rw [dist_eq_norm, dist_eq_norm]; exact A_up hρ z w).continuous

lemma A_mqc (hρ : 0 < ρ) {N : Set ℂ} (hN : IsOpen N) : MQc N (A a ρ) (5 / 3) :=
  by
  refine
    ⟨hN, (A_cont hρ).continuousOn, (A_inj hρ).injOn, fun z _ =>
      Eventually.of_forall fun r u v hu hv => ?_⟩
  have h1 := A_up (a := a) hρ u z
  have h2 := A_low (a := a) hρ v z
  rw [dist_eq_norm] at hu hv ⊢
  rw [dist_eq_norm]
  rw [hu] at h1; rw [hv] at h2
  linarith

lemma A_in {z : ℂ} (hz : z ∈ ball a ρ) : dzbar (A a ρ) z = 1 / 4 * dz (A a ρ) z :=
  by
  have h1 : HasFDerivAt (fun w : ℂ => w + conj (w - a) / 4) (wir 1 (1 / 4)) z :=
    by
    have h2 :
      HasFDerivAt (fun w : ℂ => wir 1 (1 / 4) w + -(conj a / 4)) (wir 1 (1 / 4)) z :=
      (wir 1 (1 / 4)).hasFDerivAt.add_const _
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [wir_apply, map_sub]; ring
  have h3 : HasFDerivAt (A a ρ) (wir 1 (1 / 4)) z :=
    h1.congr_of_eventuallyEq
      (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [A, dis_in (mem_ball_iff_norm.1 hw).le])
  obtain ⟨e1, e2⟩ := dz_of h3
  rw [e1, e2, mul_one]

lemma A_out (hρ : 0 < ρ) {z : ℂ} (hz : z ∉ closedBall a ρ) : dzbar (A a ρ) z = 0 :=
  by
  have hz' : ρ < ‖z - a‖ := by rwa [mem_closedBall_iff_norm, not_le] at hz
  have h0 : z - a ≠ 0 := norm_pos_iff.1 (hρ.trans hz')
  refine dz_hol ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w + (ρ : ℂ) ^ 2 / (w - a) / 4) z := by
    fun_prop (disch := exact h0)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
  rw [A, dis_out (by rwa [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hw)]

/-- **a coefficient on a disk is not trivial** -/
theorem no_corr {k : ℂ ≃ₜ ℂ} {K : ℝ} (hk : IsQCGeometric k K) {W : Set ℂ} (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) (hρ : 0 < ρ) (hD : closedBall a ρ ⊆ W) (hfr : ∀ z ∈ frontier W,
    k z = z)
    (hin : ∀ᵐ z, z ∈ ball a ρ → dzbar k z = 1 / 4 * dz k z) (hout : ∀ᵐ z, z ∈ W → z ∉ closedBall a
        ρ → dzbar k z = 0) : False := by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hk.1 hk
  have hsph : ∀ᵐ z : ℂ, z ∉ sphere a ρ :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume a ρ)
  set g : ℂ → ℂ := fun w => A a ρ (k.symm w) with hg
  have hgd : DifferentiableOn ℂ g (k '' W) := hol_quot hb (A_mqc hρ hW) (by
    filter_upwards [ae_det hk, hb.2.2, hin, hout, hsph] with z h1 h2 h3 h4 h5 hz
    have hz0 := dz_ne_zero h1.2
    by_cases hzD : z ∈ closedBall a ρ
    · have hzb : z ∈ ball a ρ := by rw [← ball_union_sphere] at hzD; exact hzD.resolve_right h5
      rw [A_in hzb, mul_right_cancel₀ hz0 (h2.symm.trans (h3 hzb))]
    · rw [A_out hρ hzD, (mul_eq_zero.1 (h2.symm.trans (h4 hz hzD))).resolve_right hz0, zero_mul])
  have hkW : IsOpen (k '' W) := k.isOpenMap _ hW
  have hkb : Bornology.IsBounded (k '' W) := ((hWb.isCompact_closure.image
      k.continuous).isBounded).subset (image_mono subset_closure)
  have hgc : Continuous g := (A_cont hρ).comp k.symm.continuous
  -- the identity `(g(w) - w)(w - a) = ρ²/4`
  have key : ∀ w ∈ k '' W, (g w - w) * (w - a) = (ρ : ℂ) ^ 2 / 4 := by
    have h1 : DiffContOnCl ℂ (fun w => (g w - w) * (w - a)) (k '' W) := ⟨(hgd.sub
        differentiableOn_id).mul (by fun_prop), by fun_prop⟩
    have h2 := Complex.eqOn_closure_of_eqOn_frontier hkb h1 (diffContOnCl_const (c := (ρ : ℂ)
        ^ 2 / 4)) (fun w hw => by
      rw [← k.image_frontier] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hzD : z ∉ closedBall a ρ := fun h => by
        rw [hW.frontier_eq] at hz; exact hz.2 (hD h)
      have hz' : ρ < ‖z - a‖ := by rwa [mem_closedBall_iff_norm, not_le] at hzD
      have h0 : z - a ≠ 0 := norm_pos_iff.1 (hρ.trans hz')
      change (A a ρ (k.symm (k z)) - k z) * (k z - a) = _
      rw [k.symm_apply_apply, hfr z hz, A, dis_out hz']; field_simp; ring)
    exact fun w hw => h2 (subset_closure hw)
  -- the point of `D` with value `a + ρ`
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set z₀ : ℂ := a + ((4 / 5 * ρ : ℝ) : ℂ) with hz₀
  have hn : ‖z₀ - a‖ ≤ ρ := by
    rw [hz₀, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hA : A a ρ z₀ = a + ρ := by
    rw [A, dis_in hn, hz₀, add_sub_cancel_left, conj_ofReal]; push_cast; ring
  have hz₀W : z₀ ∈ W := hD (mem_closedBall_iff_norm.2 hn)
  have h3 := key _ (mem_image_of_mem k hz₀W)
  have h4 : g (k z₀) = a + ρ := by rw [hg]; simp only [k.symm_apply_apply]; exact hA
  rw [h4] at h3
  have h5 : k z₀ = a + ρ / 2 := by
    have : (k z₀ - a - ρ / 2) ^ 2 = 0 := by linear_combination -h3
    linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
  -- the derivative of `g` there is `0`
  have h6 : k z₀ ∈ k '' W := mem_image_of_mem k hz₀W
  have h7 : HasDerivAt g (deriv g (k z₀)) (k z₀) := (hgd.differentiableAt (hkW.mem_nhds
      h6)).hasDerivAt
  have h8 : HasDerivAt (fun w => (g w - w) * (w - a)) ((deriv g (k z₀) - 1) * (k z₀ - a)
      + (g (k z₀) - k z₀) * 1) (k z₀) := (h7.sub (hasDerivAt_id _)).mul ((hasDerivAt_id
      _).sub_const a)
  have h9 : HasDerivAt (fun w => (g w - w) * (w - a)) 0 (k z₀) := (hasDerivAt_const _ ((ρ : ℂ)
      ^ 2 / 4)).congr_of_eventuallyEq (by
    filter_upwards [hkW.mem_nhds h6] with w hw using key w hw)
  have h10 := h8.unique h9
  rw [h4, h5] at h10
  have h11 : deriv g (k z₀) = 0 := by
    rw [h5]
    have : deriv g (a + ρ / 2) * (ρ / 2) = 0 := by linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right (div_ne_zero hρ' two_ne_zero)
  exact (Koebe.deriv_ne_zero_of_injOn hkW hgd (fun u _ v _ h => k.symm.injective (A_inj hρ h)) h6)
      h11

end MLC.Pc
