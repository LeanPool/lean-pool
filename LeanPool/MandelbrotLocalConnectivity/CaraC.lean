/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CaraB
public import LeanPool.MandelbrotLocalConnectivity.UnifC

/-!
# Carathéodory's theorem for Jordan domains: injectivity

`caratheodory : Annul.Schoenflies → CoverFacts.Caratheodory`. Let `g` be the continuous extension
of the Riemann map of the Jordan domain `U` and suppose `g u = g v` for two points `u ≠ v` of the
circle. The
images of the radii to `u` and `v` form a Jordan curve, and the disk `D` that it bounds is in `U`.
The two open sectors between the radii cover the disk without the radii, so the image of one of
them meets `D`, and is
contained in `D`. The boundary values on the arc of this sector are in the closure of `D` and in
the boundary of `U`, so they are all equal to `g u` (`arc_const`). A product of rotations of `g -
g u` vanishes
on the whole circle, so `g 0 = g u` (`rot_zero`), but `g 0 ∈ U`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Cara
open MLC.Annul MLC.CoverFacts MLC.Delay

/-! ## 1. Radii and sectors -/

lemma exp_real_inj {a b : ℝ} (h : exp (a * I) = exp (b * I)) (hab : |a - b| < 2 * π) : a = b := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h1 : a = b + n * (2 * π) := by
    have h2 := congrArg im hn
    simpa using h2
  have hp : 0 < 2 * π := by positivity
  rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos hp] at hab
  have h3 : |(n : ℝ)| < 1 := by nlinarith
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h1, h4]; simp

lemma exists_arg {ζ : ℂ} (h : ‖ζ‖ = 1) : ∃ α ∈ Ico (0 : ℝ) (2 * π), exp (α * I) = ζ := by
  have hp : 0 < 2 * π := by positivity
  obtain ⟨t, ht, h1⟩ := exists_t (z := ζ⁻¹) (by rw [norm_inv, h, inv_one])
  refine ⟨2 * π * t, ⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩, ?_⟩
  rw [← inv_inv ζ, ← h1, ex, ← exp_neg]; congr 1; push_cast; ring

/-- the two radii -/
def Rd (u v : ℂ) : Set ℂ := {z | ∃ s ∈ Icc (0 : ℝ) 1, z = s * u ∨ z = s * v}

/-- the open sector of angle `β`, from the radius of `u` -/
noncomputable def Sec (u : ℂ) (β : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I) * u) '' (Ioo 0 1 ×ˢ Ioo 0 β)

lemma Rd_symm (u v : ℂ) : Rd u v = Rd v u := by ext z; simp only [Rd, mem_ofPred_eq, or_comm]

lemma vee_image (u v : ℂ) : Unif.vee u v '' Icc 0 1 = Rd u v := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · exact ⟨1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩, Or.inl (Unif.vee_l u v h)⟩
    · exact ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, Or.inr (Unif.vee_r u v h)⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · refine ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [Unif.vee_l u v (by linarith [hs.1])]; congr 2; ring
    · refine ⟨(1 + s) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [Unif.vee_r u v (by linarith [hs.1])]; congr 2; ring

lemma norm_pt {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * exp (θ * I) * u‖ = ρ := by
  rw [norm_mul, norm_mul, hu, norm_exp_ofReal_mul_I, mul_one, mul_one, norm_real,
    Real.norm_of_nonneg hρ]

lemma Sec_ball {u : ℂ} (hu : ‖u‖ = 1) {β : ℝ} : Sec u β ⊆ ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩; rw [mem_ball_zero_iff, norm_pt hu hp.1.1.le]; exact hp.1.2

lemma Sec_conn (u : ℂ) (β : ℝ) : IsPreconnected (Sec u β) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

lemma Sec_off {u v : ℂ} (hu : ‖u‖ = 1) {β : ℝ} (hβ : β < 2 * π) (hv : v = exp (β * I) * u)
    {z : ℂ} (hz : z ∈ Sec u β) : z ∉ Rd u v :=
  by
  obtain ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩ := hz
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hvn : ‖v‖ = 1 := by rw [hv, norm_mul, norm_exp_ofReal_mul_I, hu, one_mul]
  rintro ⟨s, hs, h | h⟩ <;> beta_reduce  at h
  · have h1 := congrArg norm h
    rw [norm_pt hu hρ.1.le, norm_mul, hu, mul_one, norm_real,
      Real.norm_of_nonneg hs.1] at h1
    rw [← h1] at h
    have h2 : exp (θ * I) = exp ((0 : ℝ) * I) :=
      by
      have h3 := mul_right_cancel₀ hu0 h
      have h4 : exp (θ * I) = 1 := mul_left_cancel₀ hρ0 (by rw [h3, mul_one])
      rw [h4]; simp
    exact hθ.1.ne' (exp_real_inj h2 (by rw [sub_zero, abs_of_pos hθ.1]; linarith [hθ.2]))
  · have h1 := congrArg norm h
    rw [norm_pt hu hρ.1.le, norm_mul, hvn, mul_one, norm_real,
      Real.norm_of_nonneg hs.1] at h1
    rw [← h1, hv, ← mul_assoc] at h
    have h2 : exp (θ * I) = exp (β * I) := mul_left_cancel₀ hρ0 (mul_right_cancel₀ hu0 h)
    exact
      hθ.2.ne (exp_real_inj h2 (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.1, hθ.2]⟩))

lemma ball_cover {u v : ℂ} (hu : ‖u‖ = 1) {β : ℝ} (hv : v = exp (β * I) * u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : z ∈ Rd u v ∨ z ∈ Sec u β ∨ z ∈ Sec v (2 * π - β) :=
  by
  have hz1 := mem_ball_zero_iff.1 hz
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  by_cases h0 : z = 0
  · exact Or.inl ⟨0, by simp, Or.inl (by simp [h0])⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨α, hα, h1⟩ :=
    exists_arg (ζ := z / (‖z‖ * u))
      (by rw [norm_div, norm_mul, hu, mul_one, norm_real, norm_norm, div_self hn.ne'])
  have h2 : z = ‖z‖ * exp (α * I) * u := by rw [h1]; field_simp
  rcases hα.1.eq_or_lt with h | h
  · refine Or.inl ⟨‖z‖, ⟨hn.le, hz1.le⟩, Or.inl ?_⟩
    rw [← h] at h2; simpa using h2
  rcases lt_trichotomy α β with h3 | h3 | h3
  · exact Or.inr (Or.inl ⟨(‖z‖, α), ⟨⟨hn, hz1⟩, h, h3⟩, h2.symm⟩)
  · exact Or.inl ⟨‖z‖, ⟨hn.le, hz1.le⟩, Or.inr (by rw [hv, ← h3, ← mul_assoc]; exact h2)⟩
  · refine Or.inr (Or.inr ⟨(‖z‖, α - β), ⟨⟨hn, hz1⟩, by linarith, by linarith [hα.2]⟩, ?_⟩)
    beta_reduce
    rw [hv, mul_assoc (‖z‖ : ℂ), ← mul_assoc (exp _) (exp _) u, ← exp_add, ← add_mul, ←
      mul_assoc]
    push_cast; rw [sub_add_cancel]; exact h2.symm

/-! ## 2. A function that is constant on an arc -/

lemma rot_zero {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) {u x : ℂ} (hu : ‖u‖ = 1) {β : ℝ} (hβ : 0 < β)
    (h : ∀ θ ∈ Ioo 0 β, g (exp (θ * I) * u) = x) : g 0 = x :=
  by
  have hp : 0 < 2 * π := by positivity
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / β)
  have hn0 : (0 : ℝ) < n := (div_pos hp hβ).trans hn
  have hstep : 2 * π / n < β := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hβ] at hn; linarith
  have hs0 : 0 < 2 * π / n := div_pos hp hn0
  let r : ℕ → ℂ := fun k => exp ((2 * π / n * k : ℝ) * I)
  have hr : ∀ k, ‖r k‖ = 1 := fun k => norm_exp_ofReal_mul_I _
  have hm : ∀ k, MapsTo (fun z => r k * z) (closedBall 0 1) (closedBall 0 1) :=
    fun k z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, hr, one_mul]
      exact hz
  have hm' : ∀ k, MapsTo (fun z => r k * z) (ball 0 1) (ball 0 1) := fun k z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, hr, one_mul]; exact hz
  set F : ℂ → ℂ := fun z => ∏ k ∈ Finset.range (n + 2), (g (r k * z) - x) with hF
  have hFd : DiffContOnCl ℂ F (ball 0 1) :=
    by
    refine
      ⟨DifferentiableOn.fun_finsetProd fun k _ =>
          ((hd.comp (by fun_prop) (hm' k)).sub_const x),
        ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact
      continuousOn_finsetProd _ fun k _ =>
        (hg.comp (by fun_prop) (hm k)).sub continuousOn_const
  have hF0 : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖F z‖ ≤ 0 := fun z hz =>
    by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    obtain ⟨α, hα, h1⟩ := exists_arg (ζ := z / u) (by rw [norm_div, hz, hu, div_one])
    have hzu : z = exp (α * I) * u := by rw [h1, div_mul_cancel₀ _ hu0]
    have hq : 0 ≤ (2 * π - α) / (2 * π / n) := div_nonneg (by linarith [hα.2]) hs0.le
    set k := ⌊(2 * π - α) / (2 * π / n)⌋₊ + 1 with hk
    have k1 : (2 * π - α) < 2 * π / n * k :=
      by
      have := Nat.lt_floor_add_one ((2 * π - α) / (2 * π / n))
      rw [div_lt_iff₀ hs0] at this; rw [hk]; push_cast; linarith
    have k2 : 2 * π / n * k ≤ 2 * π - α + 2 * π / n :=
      by
      have := Nat.floor_le hq
      rw [le_div_iff₀ hs0] at this; rw [hk]; push_cast; linarith
    have k3 : k < n + 2 :=
      by
      have h3 : (k : ℝ) ≤ n + 1 :=
        by
        have h4 : 2 * π / n * k ≤ 2 * π / n * (n + 1) :=
          by
          have : 2 * π / n * (n + 1) = 2 * π + 2 * π / n := by field_simp
          rw [this]; linarith [hα.1]
        exact le_of_mul_le_mul_left h4 hs0
      have h5 : k ≤ n + 1 := by exact_mod_cast h3
      omega
    have h6 : g (r k * z) = x :=
      by
      have h7 : r k * z = exp ((α + 2 * π / n * k - 2 * π : ℝ) * I) * u :=
        by
        rw [hzu, ← mul_assoc]; congr 1
        simp only [r]
        rw [← exp_add, exp_eq_exp_iff_exists_int]
        exact ⟨1, by push_cast; ring⟩
      rw [h7]; exact h _ ⟨by linarith, by linarith⟩
    rw [hF]; beta_reduce
    rw [Finset.prod_eq_zero (Finset.mem_range.2 k3) (by rw [h6, sub_self]), norm_zero]
  have h1 :=
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hFd hF0
      (subset_closure (mem_ball_self one_pos))
  have h2 : F 0 = (g 0 - x) ^ (n + 2) := by simp [hF]
  have h3 : F 0 = 0 := norm_le_zero_iff.1 h1
  rw [h2] at h3
  exact sub_eq_zero.1 (pow_eq_zero_iff (by omega) |>.1 h3)

/-! ## 3. Injectivity on the circle -/

section
variable {φ g : ℂ → ℂ} {U : Set ℂ} {w : ℂ} (H : RiemannMap φ U w)
  (hg : ContinuousOn g (closedBall 0 1)) (he : EqOn g φ (ball 0 1))
include H hg he

omit hg in
lemma g_mem {z : ℂ} (hz : ‖z‖ < 1) : g z ∈ U := by
  have := mem_ball_zero_iff.2 hz
  rw [he this]; exact H.maps this

lemma arc_const {u v : ℂ} (hu : ‖u‖ = 1) (hv1 : ‖v‖ = 1) (huv : g v = g u) {τ : ℂ ≃ₜ ℂ}
    (hτ : τ '' sphere 0 1 = g '' Rd u v) (hD : τ '' ball 0 1 ⊆ U) {β : ℝ} (hβ : β < 2 * π)
    (hv : v = exp (β * I) * u) (hmeet : ∃ p ∈ Sec u β, ‖τ.symm (g p)‖ < 1) :
    ∀ θ ∈ Ioo 0 β, g (exp (θ * I) * u) = g u :=
  by
  have hrd : ∀ r ∈ Rd u v, ‖r‖ < 1 ∨ g r = g u :=
    by
    rintro r ⟨s, hs, h⟩
    rcases hs.2.lt_or_eq with h1 | rfl
    · left
      rcases h with rfl | rfl
      · rwa [norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hs.1]
      · rwa [norm_mul, hv1, mul_one, norm_real, Real.norm_of_nonneg hs.1]
    · right
      rcases h with rfl | rfl
      · simp
      · simpa using huv
  have huU := (bd_front H hg he hu).2
  have hoff : ∀ p ∈ Sec u β, ‖τ.symm (g p)‖ ≠ 1 := fun p hp h =>
    by
    have h1 : g p ∈ g '' Rd u v := by rw [← hτ]; exact ⟨_, mem_sphere_zero_iff_norm.2 h,
        τ.apply_symm_apply _⟩
    obtain ⟨r, hr, hrp⟩ := h1
    have hpb := Sec_ball hu hp
    rcases hrd r hr with h2 | h2
    · have h3 := mem_ball_zero_iff.2 h2
      rw [he h3, he hpb] at hrp
      exact Sec_off hu hβ hv hp (H.inj h3 hpb hrp ▸ hr)
    · exact huU (by rw [← h2, hrp]; exact g_mem H he (mem_ball_zero_iff.1 hpb))
  have hin : ∀ p ∈ Sec u β, ‖τ.symm (g p)‖ < 1 :=
    by
    rcases
      QcCompo.dich (Sec_conn u β) (f := fun p => τ.symm (g p))
        (τ.symm.continuous.comp_continuousOn
          (hg.mono ((Sec_ball hu).trans ball_subset_closedBall)))
        hoff with
      h | h
    · exact h
    · obtain ⟨p, hp, h1⟩ := hmeet
      exact absurd (h p hp) (not_lt.2 h1.le)
  intro θ hθ
  have hq1 : ‖exp (θ * I) * u‖ = 1 := by rw [norm_mul, hu, norm_exp_ofReal_mul_I, one_mul]
  have hle : ‖τ.symm (g (exp (θ * I) * u))‖ ≤ 1 :=
    by
    have h1 :
      ContinuousOn (fun ρ : ℝ => ‖τ.symm (g ((ρ : ℂ) * exp (θ * I) * u))‖) (Icc 0 1) :=
      (τ.symm.continuous.comp_continuousOn
          (hg.comp (by fun_prop) fun ρ hρ => by
            rw [mem_closedBall_zero_iff, norm_pt hu hρ.1]; exact hρ.2)).norm
    have h2 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact right_mem_Icc.2 zero_le_one
    have := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h3 :=
      (h1 1 (right_mem_Icc.2 zero_le_one)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have h4 :=
      le_of_tendsto h3 (b := 1)
        (by
          filter_upwards [self_mem_nhdsWithin] with ρ hρ
          exact (hin _ ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩).le)
    simpa using h4
  rcases hle.lt_or_eq with h | h
  · exact
      absurd (hD ⟨_, mem_ball_zero_iff.2 h, τ.apply_symm_apply _⟩) (bd_front H hg he hq1).2
  · have h1 : g (exp (θ * I) * u) ∈ g '' Rd u v := by
      rw [← hτ]
      exact ⟨_, mem_sphere_zero_iff_norm.2 h, τ.apply_symm_apply _⟩
    obtain ⟨r, hr, hrp⟩ := h1
    rcases hrd r hr with h2 | h2
    · exact absurd (hrp ▸ g_mem H he h2) (bd_front H hg he hq1).2
    · rw [← hrp, h2]

theorem circle_inj (hS : Schoenflies) {σ : ℂ ≃ₜ ℂ} (hσ : U = σ '' ball 0 1) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : g u = g v) : u = v :=
  by
  by_contra hne
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  set γ := Unif.vee u v with hγ
  have hγn : ∀ t, ‖γ t‖ = |1 - 2 * t| := fun t => by rw [hγ, Unif.vee_norm hu hv, mul_one]
  have hγi : Injective γ := Unif.vee_inj one_pos hu hv hne
  have hγc : Continuous γ := Unif.vee_cont u v
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, hγn];
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hγb : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1 := fun t ht => by
    rw [hγn]
    exact abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have g0 : γ 0 = u := by rw [hγ, Unif.vee_l u v (by norm_num)]; simp
  have g1 : γ 1 = v := by rw [hγ, Unif.vee_r u v (by norm_num)]; norm_num
  have huU := (bd_front H hg he hu).2
  obtain ⟨τ, hτ⟩ :=
    hS (fun t => g (γ t)) (hg.comp hγc.continuousOn hγm) (by rw [g0, g1, huv])
      (by
        have key : ∀ t ∈ Ioo (0 : ℝ) 1, g (γ 0) ≠ g (γ t) := fun t ht h1 =>
          huU (by rw [← g0, h1]; exact g_mem H he (hγb t ht))
        intro s hs t ht h1
        rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
        · rfl
        · exact absurd h1 (key t ⟨ht0, ht.2⟩)
        · exact absurd h1.symm (key s ⟨hs0, hs.2⟩)
        · have e1 := mem_ball_zero_iff.2 (hγb s ⟨hs0, hs.2⟩)
          have e2 := mem_ball_zero_iff.2 (hγb t ⟨ht0, ht.2⟩)
          beta_reduce  at h1
          rw [he e1, he e2] at h1
          exact hγi (H.inj e1 e2 h1))
  have hτ' : τ '' sphere 0 1 = g '' Rd u v := by
    rw [hτ, ← vee_image, image_image]
      -- the disk is in `U`
  have hcl : closure U ⊆ σ '' closedBall 0 1 := by
    rw [hσ]; exact
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image σ.continuous).isClosed
  have hJcl : ∀ x ∈ τ '' sphere 0 1, ‖σ.symm x‖ ≤ 1 :=
    by
    rw [hτ]; rintro _ ⟨t, ht, rfl⟩
    have h1 : g (γ t) ∈ closure U :=
      by
      rcases (mem_closedBall_zero_iff.1 (hγm t ht)).lt_or_eq with h | h
      · exact subset_closure (g_mem H he h)
      · exact (bd_front H hg he h).1
    obtain ⟨y, hy, h2⟩ := hcl h1
    beta_reduce
    rw [← h2, σ.symm_apply_apply]; exact mem_closedBall_zero_iff.1 hy
  have hD : τ '' ball 0 1 ⊆ U :=
    by
    have h1 : ∀ v ∈ {v : ℂ | 1 < ‖v‖}, ‖τ.symm (σ v)‖ ≠ 1 := fun v hv h =>
      by
      have := hJcl (σ v) ⟨_, mem_sphere_zero_iff_norm.2 h, τ.apply_symm_apply _⟩
      rw [σ.symm_apply_apply] at this; exact absurd hv (not_lt.2 this)
    have h2 : ∀ v ∈ {v : ℂ | 1 < ‖v‖}, 1 < ‖τ.symm (σ v)‖ :=
      by
      rcases
        QcCompo.dich (MotionFacts.out_conn 1 one_pos) (f := fun v => τ.symm (σ v))
          (τ.symm.continuous.comp σ.continuous).continuousOn h1 with
        h | h
      · exfalso
        refine not_cover σ τ fun x => ?_
        by_cases hx : ‖σ.symm x‖ ≤ 1
        · exact Or.inl hx
        · right
          have := h _ (not_le.1 hx)
          beta_reduce  at this; rw [σ.apply_symm_apply] at this; exact this.le
      · exact h
    have h3 : σ.symm '' (τ '' ball 0 1) ⊆ interior (closedBall 0 1) :=
      by
      refine interior_maximal ?_ (σ.symm.isOpenMap _ (τ.isOpenMap _ isOpen_ball))
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra! h
      have := h2 _ h
      rw [σ.apply_symm_apply, τ.symm_apply_apply] at this
      exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 this.le)
    rw [interior_closedBall _ one_ne_zero] at h3
    intro x hx
    rw [hσ];
    exact
      ⟨_, h3 ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
        -- the angle
  obtain ⟨β, hβ, hβv⟩ := exists_arg (ζ := v / u) (by rw [norm_div, hu, hv, div_one])
  have hvβ : v = exp (β * I) * u := by rw [hβv, div_mul_cancel₀ _ hu0]
  have hβ0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => hne (by rw [hvβ, ← h]; simp)
  have huβ : u = exp ((2 * π - β : ℝ) * I) * v :=
    by
    rw [hvβ, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
    push_cast; rw [exp_two_pi_mul_I, one_mul]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := H.diff.congr he
  have hend : ∀ x, g 0 = x → x ∉ U → False := fun x h1 h2 =>
    h2
      (h1 ▸ g_mem H he (by simp))
        -- a point of the disk
  have h1 : τ 0 ∈ U := hD ⟨0, by simp, rfl⟩
  have h2 := φ_iv H h1
  have h3 := iv_mem H h1
  have h4 : g (iv φ (τ 0)) = τ 0 := by rw [he h3, h2]
  have h5 : ‖τ.symm (g (iv φ (τ 0)))‖ < 1 := by rw [h4, τ.symm_apply_apply]; simp
  rcases ball_cover hu hvβ h3 with h | h | h
  · have h6 : g (iv φ (τ 0)) ∈ τ '' sphere 0 1 := by rw [hτ']; exact ⟨_, h, rfl⟩
    obtain ⟨y, hy, h7⟩ := h6
    rw [← h7, τ.symm_apply_apply, mem_sphere_zero_iff_norm.1 hy] at h5; exact lt_irrefl _ h5
  · exact
      hend _
        (rot_zero hg hgd hu hβ0
          (arc_const H hg he hu hv huv.symm hτ' hD hβ.2 hvβ ⟨_, h, h5⟩))
        huU
  · exact
      hend _
        (rot_zero hg hgd hv (by linarith [hβ.2])
          (arc_const H hg he hv hu huv (by rw [hτ', Rd_symm]) hD (by linarith) huβ
            ⟨_, h, h5⟩))
        (bd_front H hg he hv).2

end

/-- **Carathéodory's theorem** for bounded Jordan domains -/
theorem caratheodory (hS : Schoenflies) : Caratheodory := fun φ U w H hb hJ =>
  by
  have hU : IsOpen U := by
    rw [← H.image, isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    rw [←
      ((H.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt).map_nhds_eq
        (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj hz)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  have hUc : IsPreconnected U := by rw [← H.image]; exact
    (convex_ball _ _).isPreconnected.image _ H.diff.continuousOn
  obtain ⟨σ, -, hσ⟩ := jordan_ball hS hU hUc ⟨w, H.mem⟩ hb hJ
  obtain ⟨g, hg, he⟩ := cont_ext H hb hσ
  refine ⟨g, hg, fun a ha b hb h => ?_, he⟩
  rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h1 | h1 <;>
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h2 | h2
  · have e1 := mem_ball_zero_iff.2 h1
    have e2 := mem_ball_zero_iff.2 h2
    rw [he e1, he e2] at h; exact H.inj e1 e2 h
  · exact absurd (h ▸ g_mem H he h1) (bd_front H hg he h2).2
  · exact absurd (h ▸ g_mem H he h2) (bd_front H hg he h1).2
  · exact circle_inj H hg he hS hσ h1 h2 h

end MLC.Cara
