/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MotionFacts
public import LeanPool.MandelbrotLocalConnectivity.AnnulD

/-!
# Quasiconformal maps of closed Jordan domains

Preparations for `Centers.QcDisk`, following `notes-review/Mori-proof.md`.

* `ball_maps`: a homeomorphism of the closed unit disk maps the open disk into the open disk
  (winding numbers).
* `small`: a lift `h : 𝔻 → 𝔻` of a homeomorphism of dilatation at most `3` is equicontinuous at
  small hyperbolic scales, uniformly in `h`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.Mori
open MLC.CoverFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack MLC.Moving MLC.Pick MLC.MotionFacts

/-! ## 1. Homeomorphisms of the closed disk -/

/-- a homeomorphism `g` of the closed disk, with inverse `k`, preserves the open disk -/
lemma ball_maps {g k : ℂ → ℂ} (gc : ContinuousOn g (closedBall 0 1))
    (kc : ContinuousOn k (closedBall 0 1)) (gm : MapsTo g (closedBall 0 1) (closedBall 0 1))
    (kg : ∀ x ∈ closedBall (0 : ℂ) 1, k (g x) = x)
    (gk : ∀ x ∈ closedBall (0 : ℂ) 1, g (k x) = x) : MapsTo g (ball 0 1) (ball 0 1) :=
  by
  intro a ha
  rw [mem_ball_zero_iff] at ha ⊢
  by_contra! hb
  have ha' : a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ha.le
  set r : ℝ := (1 - ‖a‖) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  set c : ℝ → ℂ := fun t => a + r * exp (2 * π * I * t) with hc
  have hcc : Continuous c := by fun_prop
  have hcm : ∀ t, c t ∈ closedBall (0 : ℂ) 1 := fun t =>
    by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
      show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
    linarith
  have hca : ∀ t, c t ≠ a := fun t h =>
    by
    have : (r : ℂ) * exp (2 * π * I * t) = 0 := by simpa [hc] using h
    exact mul_ne_zero hrc (exp_ne_zero _) this
  have hc1 : c 1 = c 0 := by
    simp only [hc, ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero, exp_two_pi_mul_I]
  have hsm : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, ‖(z.re : ℂ) * g (c z.im)‖ ≤ z.re :=
    fun z hz => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hz.1.1]
    exact mul_le_of_le_one_right hz.1.1 (mem_closedBall_zero_iff.1 (gm (hcm _)))
  have hsm' :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, (z.re : ℂ) * g (c z.im) ∈ closedBall (0 : ℂ) 1 :=
    fun z hz => mem_closedBall_zero_iff.2 ((hsm z hz).trans hz.1.2)
  have hgc : Continuous fun z : ℂ => g (c z.im) :=
    gc.comp_continuous (hcc.comp continuous_im) fun z => hcm _
  have key : FreeHtpy { a }ᶜ (fun _ => k 0) c :=
    by
    refine
      ⟨fun z => k ((z.re : ℂ) * g (c z.im)),
        kc.comp ((continuous_ofReal.comp continuous_re).mul hgc).continuousOn hsm', ?_, ?_,
        ?_, ?_⟩
    · intro z hz h
      have h1 : (z.re : ℂ) * g (c z.im) = g a := by
        rw [← gk _ (hsm' z hz), show k ((z.re : ℂ) * g (c z.im)) = a from h]
      have h2 := hsm z hz
      rw [h1] at h2
      have h3 : z.re = 1 := le_antisymm hz.1.2 (hb.trans h2)
      rw [h3, ofReal_one, one_mul] at h1
      exact hca z.im (by rw [← kg _ (hcm z.im), h1, kg _ ha'])
    · intro t _; simp
    · intro t _
      have : k (g (c t)) = c t := kg _ (hcm t)
      simpa using this
    · intro s _
      simp [hc1]
  have h1 := key.wind_eq (x := a) (by simp)
  have k0a : k 0 - a ≠ 0 := fun h =>
    by
    have h2 := gk 0 (mem_closedBall_self zero_le_one)
    rw [sub_eq_zero.1 h] at h2
    rw [h2, norm_zero] at hb; linarith
  have h2 :=
    ArmLoop.wind_eq (J := fun _ => k 0) (q := a) (L := fun _ => log (k 0 - a))
      continuousOn_const fun t _ => exp_log k0a
  have h3 :=
    ArmLoop.wind_eq (J := c) (q := a) (L := fun t : ℝ => log r + 2 * π * I * t)
      (by fun_prop) fun t _ => by rw [exp_add, exp_log hrc]; simp [hc]
  rw [← h1] at h3
  rw [sub_self] at h2
  rw [← h2] at h3
  simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, add_zero,
    add_sub_cancel_left] at h3
  exact two_pi_I_ne_zero h3

/-! ## 2. Small scales -/

/-- `|u - v| ≤ 2 |φ_v(u)|` -/
lemma sub_le {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u - v‖ ≤ 2 * ‖φ v u‖ := by
  have h1 : u - v = φ v u * (1 - conj v * u) := by rw [φ, div_mul_cancel₀ _ (den_ne hv hu)]
  have h2 : ‖1 - conj v * u‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg u, norm_nonneg v]
  rw [h1, norm_mul, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- the radius that belongs to `r` -/
noncomputable def ρ₁ (r : ℝ) : ℝ := Real.exp (-(6 * π ^ 2 / Real.log (1 + r)))

lemma ρ₁_pos (r : ℝ) : 0 < ρ₁ r := Real.exp_pos _
lemma ρ₁_lt {r : ℝ} (hr : 0 < r) : ρ₁ r < 1 := by
  have := Real.log_pos (by linarith : (1 : ℝ) < 1 + r)
  rw [ρ₁, Real.exp_lt_one_iff, neg_lt_zero]; positivity

/-- small scales, base point `0`; compare `MotionFacts.half` -/
theorem small₀ (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k)
    (hQ : Centers.Qc 3 H) (h0 : h 0 = 0) {v : ℂ} (hv : ‖v‖ ≤ ρ₁ r) : ‖h v‖ ≤ 3 * r :=
  by
  have hρ := ρ₁_pos r
  have hρ1 := ρ₁_lt hr0
  have hl : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have hlog : Real.log (1 / ρ₁ r) = 6 * π ^ 2 / Real.log (1 + r) := by
    rw [one_div, Real.log_inv, ρ₁, Real.log_exp, neg_neg]
  generalize ρ₁ r = ρ at hv hρ hρ1 hlog
  have hKs := img_sub L hρ1
  obtain ⟨Φ, Θ, X⟩ :=
    extRiemann hRM _ (img_compact L hρ1) (img_conn L hρ hρ1) (img_full L hρ hρ1)
      (img_nontrivial L hρ hρ1)
  have hdis : Disjoint (h '' closedBall 0 ρ) {v : ℂ | 1 ≤ ‖v‖} :=
    Set.disjoint_left.2 fun v h1 h2 => absurd (mem_ball_zero_iff.1 (hKs h1)) (not_lt.2 h2)
  have hYb :
    ∀ v ∈ (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ,
      v ∈ ball (0 : ℂ) 1 ∧ v ∉ h '' closedBall 0 ρ :=
    fun v hv => by
    rw [mem_compl_iff, mem_union, not_or] at hv
    exact ⟨mem_ball_zero_iff.2 (not_le.1 hv.2), hv.1⟩
  obtain ⟨P, m, A⟩ :=
    exists_AC hU X (img_compact L hρ1) (img_nontrivial L hρ hρ1)
      (isClosed_le continuous_const continuous_norm) hdis (ring_conn L hρ hρ1)
      (isBounded_ball.subset fun v hv => (hYb v hv).1)
  obtain ⟨hm, F, n, hn, f1, f2, f3⟩ := ring_big hRQ L hQ h0 hρ hρ1 A
  have hm0 := A.h_pos
  have hPb : MapsTo P (S m) (ball 0 1) := fun z hz => (hYb _ (A.maps hz)).1
  have hr : (Real.exp (π / m) - 1) / (Real.exp (π / m) + 1) < r :=
    by
    have h1 : π / m ≤ Real.log (1 + r) :=
      by
      rw [hlog, div_le_iff₀ (by positivity), div_le_iff₀ hl] at hm
      rw [div_le_iff₀ hm0]
      have : π * (6 * π) ≤ Real.log (1 + r) * m * (6 * π) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by linarith)] at h2
    have h3 : 1 < Real.exp (π / m) := Real.one_lt_exp_iff.2 (by positivity)
    rw [div_lt_iff₀ (by positivity)];
    nlinarith
      -- the core curve
  set z₁ : ℂ := ((m / 2 : ℝ) : ℂ) * I with hz₁
  have hz : ∀ t : ℝ, z₁ + t ∈ S m := fun t => by
    refine ⟨?_, ?_⟩ <;>
        simp only [hz₁, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;>
      linarith
  have hz0 : z₁ ∈ S m := mid_mem hm0
  set Γ : ℝ → ℂ := fun t => P (z₁ + t) with hΓ
  have hΓc : ContinuousOn Γ (Icc 0 1) :=
    A.diff.continuousOn.comp (by fun_prop) fun t _ => hz t
  have hΓ1 : Γ 0 = Γ 1 := by simp only [hΓ, ofReal_zero, add_zero, ofReal_one]; exact (A.period _
      hz0).symm
  have hw0 : ArmLoop.wind Γ 0 ≠ 0 := fun h =>
    by
    have h3 :=
      ArmLoop.wind_eq (J := Γ) (q := 0) (L := fun t => -(2 * π * I) * F (z₁ + t))
        (continuousOn_const.mul (f1.comp (by fun_prop) fun t _ => hz t))
        (fun t _ => by rw [sub_zero]; exact f2 _ (hz t))
    beta_reduce  at h3
    rw [h, mul_zero, ofReal_one, ofReal_zero, add_zero, f3 _ hz0,
      show -(2 * π * I) * (F z₁ + n) - -(2 * π * I) * F z₁ = -(2 * π * I) * (n : ℂ) by
        ring] at h3
    exact hn (by exact_mod_cast (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 tpi))
  have h0K : (0 : ℂ) ∈ h '' closedBall 0 ρ := ⟨0, mem_closedBall_self hρ.le, h0⟩
  have hvK : h v ∈ h '' closedBall 0 ρ := ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
  have hc := mem_ball_zero_iff.1 (hPb hz0)
  have hin : ∀ q ∈ h '' closedBall 0 ρ, ‖φ (P z₁) q‖ < r := fun q hq =>
    by
    refine
      wind_ball hΓc hΓ1 hc hr1.le (fun t _ => mem_ball_zero_iff.1 (hPb (hz t)))
        (fun t ht => (core_short' hm0 A.diff hPb ht).trans_lt hr) ?_
    rw [ArmLoop.wind_const hΓc hΓ1 (img_conn L hρ hρ1).isPreconnected
        (fun q hq t _ e =>
          (hYb _ (A.maps (hz t))).2 (by rw [show P (z₁ + t) = q from e]; exact hq))
        hq h0K]
    exact hw0
  have h1 := hin _ h0K
  rw [show φ (P z₁) 0 = -P z₁ by simp [φ], norm_neg] at h1
  have h2 := sub_le (mem_ball_zero_iff.1 (hKs hvK)) hc
  have h3 := hin _ hvK
  have h4 := norm_le_norm_sub_add (h v) (P z₁)
  linarith

/-- **small scales** -/
theorem small (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hRQ : RingQc) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k)
    (hQ : Centers.Qc 3 H) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (huv : ‖φ u v‖ ≤ ρ₁ r) :
    ‖h u - h v‖ ≤ 6 * r :=
  by
  have h2 := small₀ hU hRM hRQ hr0 hr1 (L.rebase hu) hQ (by rw [phi_self0]; simp [φ]) huv
  beta_reduce  at h2
  rw [φ_neg hu hv] at h2
  have m1 : ∀ x : ℂ, ‖x‖ < 1 → ‖h x‖ < 1 := fun x hx =>
    mem_ball_zero_iff.1 (L.hm (mem_ball_zero_iff.2 hx))
  have h3 := sub_le (m1 v hv) (m1 u hu)
  rw [norm_sub_rev]; linarith

end MLC.Mori
