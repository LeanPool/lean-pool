/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf

/-! # The continued restriction in a slice

`collar`: the restriction of the base map of a slice over `Q` extends over a collar of `Q`. So
(`ql_near`) **for `h` near `h₀`, `fn h` is quadratic-like over `Q`**, from the hypotheses of
`HC.Slice` alone.
-/

public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

noncomputable section
namespace MLC.Dh
open MLC.HC

/--
a map continuous near the closed unit disk that maps it into an open set does so on a larger disk
-/
lemma room {F : ℂ → ℂ} {R : ℝ} {O : Set ℂ} (hR : 1 < R) (hF : ContinuousOn F (ball 0 R))
    (hO : IsOpen O) (h : MapsTo F (closedBall 0 1) O) :
    ∃ R', 1 < R' ∧ R' ≤ R ∧ MapsTo F (ball 0 R') O :=
  by
  have h1 : IsOpen (ball (0 : ℂ) R ∩ F ⁻¹' O) := hF.isOpen_inter_preimage isOpen_ball hO
  obtain ⟨δ, hδ, h2⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open h1 fun z hz =>
      ⟨closedBall_subset_ball hR hz, h hz⟩
  refine ⟨min R (1 + δ), lt_min hR (by linarith), min_le_left _ _, fun z hz => ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  refine (h2 ?_).2
  rw [thickening_closedBall hδ zero_le_one, mem_ball_zero_iff]; linarith [hz.2]

/--
a parametrization of an analytic disk with a given center, on a disk larger than the unit disk
-/
lemma disk_at {Q : Set ℂ} (hQ : ADisk Q) {c : ℂ} (hc : c ∈ Q) :
    ∃ (φ : ℂ → ℂ) (R : ℝ),
      1 < R ∧
        DifferentiableOn ℂ φ (ball 0 R) ∧
          InjOn φ (ball 0 R) ∧ φ '' ball 0 1 = Q ∧ φ 0 = c :=
  by
  obtain ⟨χ, R, hR, h1, h2, h3⟩ := hQ
  rw [← h3] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  have hb1 := mem_ball_zero_iff.1 hb
  obtain ⟨R₀, r1, r2⟩ : ∃ R₀ : ℝ, 1 < R₀ ∧ ‖b‖ * R₀ < 1 :=
    by
    refine ⟨2 / (1 + ‖b‖), by rw [one_lt_div (by positivity)]; linarith, ?_⟩
    rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith
  have hden : ∀ t ∈ ball (0 : ℂ) R₀, 1 + conj b * t ≠ 0 := fun t ht h =>
    by
    have h4 : ‖conj b * t‖ = 1 := by
      rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h4
    have := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ht).le (norm_nonneg b)
    linarith
  have hmd : DifferentiableOn ℂ (moeb b) (ball 0 R₀) := fun t ht =>
    by
    unfold moeb
    have e1 : DifferentiableAt ℂ (fun t : ℂ => 1 + conj b * t) t :=
      (differentiableAt_id.const_mul (conj b)).const_add 1
    exact ((differentiableAt_id.add_const b).div e1 (hden t ht)).differentiableWithinAt
  have hmi : InjOn (moeb b) (ball 0 R₀) := fun z hz w hw h =>
    by
    rw [moeb, moeb, div_eq_div_iff (hden z hz) (hden w hw)] at h
    have h3 : (z - w) * (1 - conj b * b) = 0 := by linear_combination h
    refine sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right fun h4 => ?_)
    have h5 : ‖conj b * b‖ = 1 := by rw [← sub_eq_zero.1 h4, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h5
    nlinarith [norm_nonneg b]
  obtain ⟨R', s1, s2, s3⟩ :=
    room r1 hmd.continuousOn isOpen_ball (O := ball 0 R) fun t ht =>
      by
      rcases (mem_closedBall_zero_iff.1 ht).lt_or_eq with h | h
      · exact ball_subset_ball hR.le (moeb_maps hb1 (mem_ball_zero_iff.2 h))
      · rw [mem_ball_zero_iff, moeb_circle hb1 h]; exact hR
  exact
    ⟨fun t => χ (moeb b t), R', s1, h1.comp (hmd.mono (ball_subset_ball s2)) s3,
      h2.comp (hmi.mono (ball_subset_ball s2)) s3, by
      rw [show (fun t => χ (moeb b t)) = χ ∘ moeb b from rfl, image_comp, moeb_image hb1,
        h3],
      by simp only [moeb_zero]⟩

/-- a holomorphic square root on a disk -/
lemma sqrt_R {q : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hq : DifferentiableOn ℂ q (ball 0 R))
    (h0 : ∀ z ∈ ball (0 : ℂ) R, q z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, s z ^ 2 = q z :=
  by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have m1 : MapsTo (fun t : ℂ => (R : ℂ) * t) (ball 0 1) (ball 0 R) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le];
    nlinarith
  have m2 : MapsTo (fun t : ℂ => t / R) (ball 0 R) (ball 0 1) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢;
    rwa [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
  obtain ⟨s, s1, s2⟩ :=
    HC.exists_sqrt' (q := fun t => q (R * t)) (hq.comp (by fun_prop) m1) fun t ht =>
      h0 _ (m1 ht)
  exact
    ⟨fun t => s (t / R), s1.comp (by fun_prop) m2, fun z hz => by
      rw [s2 _ (m2 hz), mul_div_cancel₀ _ hRc]⟩

/-- **the restriction over an analytic disk extends over a collar** -/
theorem collar {g : ℂ → ℂ} {U V Q : Set ℂ} (h : QL g U V) (hQ : ADisk Q)
    (hQU : closure Q ⊆ U) (h0 : g 0 ∈ Q) (hs : closure (cs g U Q) ⊆ Q) :
    ∃ (ψ φ : ℂ → ℂ) (R : ℝ), Collar g ψ φ R Q ∧ φ 0 = g 0 :=
  by
  have hUo := h.isOpen
  obtain ⟨⟨Ψ, Φ, a1, a2, a3⟩, -, hUV⟩ := h
  obtain ⟨X, x1, x2, x3, x4⟩ := a2.exists_inv
  obtain ⟨φ, R, hR, f1, f2, f3, f4⟩ := disk_at hQ h0
  have hVo : IsOpen V := isOpen_unif a2
  have hcl :
    ∀ {F : ℂ → ℂ} {R : ℝ},
      1 < R → ContinuousOn F (ball 0 R) → F '' closedBall 0 1 ⊆ closure (F '' ball 0 1) :=
    fun {F R} hR hF => by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact
      ContinuousOn.image_closure
        (hF.mono (by rw [closure_ball _ one_ne_zero]; exact closedBall_subset_ball hR))
  obtain ⟨R₁, r1, r2, r3⟩ :=
    room hR f1.continuousOn hVo fun t ht =>
      (hQU.trans (subset_closure.trans hUV))
        (by rw [← f3]; exact hcl hR f1.continuousOn (mem_image_of_mem φ ht))
  have hR₁ : 0 < R₁ := one_pos.trans r1
  have b1 : ball (0 : ℂ) R₁ ⊆ ball 0 R := ball_subset_ball r2
  set κ : ℂ → ℂ := fun t => X (φ t) with hκ
  have hκd : DifferentiableOn ℂ κ (ball 0 R₁) := x1.comp (f1.mono b1) r3
  have hκm : ∀ t ∈ ball (0 : ℂ) R₁, κ t ∈ ball (0 : ℂ) 1 := fun t ht => x2 (r3 ht)
  have hκφ : ∀ t ∈ ball (0 : ℂ) R₁, Φ (κ t) = φ t := fun t ht => x4 _ (r3 ht)
  have hκi : InjOn κ (ball 0 R₁) := fun x hx x' hx' e =>
    f2 (b1 hx) (b1 hx') (by rw [← hκφ x hx, ← hκφ x' hx', e])
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) R₁ := mem_ball_self hR₁
  have hκ0 : κ 0 = 0 := by simp only [hκ, f4]; rw [← a2.zero]; exact x3 0 (mem_ball_self one_pos)
  have hk : ∀ x, κ x = x * dslope κ 0 x := fun x =>
    by
    have := sub_smul_dslope κ 0 x
    rw [hκ0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  obtain ⟨r, hrd, hr2⟩ :=
    sqrt_R hR₁ (q := dslope κ 0)
      ((Complex.differentiableOn_dslope (ball_mem_nhds 0 hR₁)).2 hκd) fun x hx h1 =>
      by
      by_cases hx0 : x = 0
      · subst hx0; rw [dslope_same] at h1
        exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hκd hκi h00 h1
      · have := hk x
        rw [h1, mul_zero, ← hκ0] at this
        exact hx0 (hκi hx h00 this)
  obtain ⟨R₂, q1, q2, q3⟩ :=
    room (F := fun t : ℂ => t ^ 2) (R := R₁) r1 (by fun_prop)
      (isOpen_ball (x := (0 : ℂ)) (ε := R₁)) fun t ht =>
      by
      rw [mem_closedBall_zero_iff] at ht
      rw [mem_ball_zero_iff, norm_pow]; exact (pow_le_one₀ (norm_nonneg _) ht).trans_lt r1
  set l : ℂ → ℂ := fun t => t * r (t ^ 2) with hl
  have hlsq : ∀ t ∈ ball (0 : ℂ) R₂, l t ^ 2 = κ (t ^ 2) := fun t ht => by
    simp only [hl]
    rw [mul_pow, hr2 _ (q3 ht), ← hk]
  have hlm : ∀ t ∈ ball (0 : ℂ) R₂, l t ∈ ball (0 : ℂ) 1 := fun t ht =>
    by
    have h1 := mem_ball_zero_iff.1 (hκm _ (q3 ht))
    rw [← hlsq t ht, norm_pow] at h1
    exact mem_ball_zero_iff.2 ((pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
  have hld : DifferentiableOn ℂ l (ball 0 R₂) :=
    differentiableOn_id.mul (hrd.comp (differentiable_pow 2).differentiableOn q3)
  have hneg : ∀ t, l (-t) = -l t := fun t => by simp only [hl, neg_sq]; ring
  have hli : InjOn l (ball 0 R₂) := by
    intro t ht t' ht' e
    have h1 : t ^ 2 = t' ^ 2 := hκi (q3 ht) (q3 ht') (by rw [← hlsq t ht, ← hlsq t' ht', e])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact h2
    · rw [h2, hneg] at e
      have h3 : l t' = 0 := self_eq_neg.1 e.symm
      have h4 : κ (t' ^ 2) = κ 0 := by rw [← hlsq t' ht', h3, hκ0]; ring
      have h5 := hκi (q3 ht') h00 h4
      rw [h2, pow_eq_zero_iff two_ne_zero |>.1 h5, neg_zero]
  have hg : ∀ t ∈ ball (0 : ℂ) R₂, g (Ψ (l t)) = φ (t ^ 2) := fun t ht => by
    rw [a3 _ (hlm t ht), hlsq t ht, hκφ _ (q3 ht)]
  set ψ : ℂ → ℂ := fun t => Ψ (l t) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 R₂) := a1.diff.comp hld hlm
  have hψ0 : ψ 0 = 0 := by simp only [hψ, hl, zero_mul]; exact a1.zero
  have b2 : ball (0 : ℂ) 1 ⊆ ball 0 R₂ := ball_subset_ball q1.le
  have him : ψ '' ball 0 1 ⊆ cs g U Q :=
    by
    refine
      ((convex_ball (0 : ℂ) 1).isPreconnected.image _
            (hψd.continuousOn.mono b2)).subset_connectedComponentIn
        ⟨0, mem_ball_self one_pos, hψ0⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by rw [← a1.image]; exact mem_image_of_mem Ψ (hlm t (b2 ht)), ?_⟩
    rw [hg t (b2 ht), ← f3]; exact mem_image_of_mem φ (sq_mem_ball ht)
  have hQo : IsOpen Q :=
    isOpen_unif (a := φ 0)
      ⟨f1.mono (ball_subset_ball hR.le), f2.mono (ball_subset_ball hR.le), f3, rfl⟩
  obtain ⟨R₃, s1, s2, s3⟩ :=
    room q1 hψd.continuousOn hQo fun t ht =>
      hs (closure_mono him (hcl q1 hψd.continuousOn (mem_image_of_mem ψ ht)))
  have b3 : ball (0 : ℂ) R₃ ⊆ ball 0 R₂ := ball_subset_ball s2
  have b4 : ball (0 : ℂ) R₃ ⊆ ball 0 R := ball_subset_ball (s2.trans (q2.trans r2))
  exact
    ⟨ψ, φ, R₃,
      ⟨s1, hψd.mono b3, fun x hx y hy e =>
        hli (b3 hx) (b3 hy) (a1.inj (hlm _ (b3 hx)) (hlm _ (b3 hy)) e), f1.mono b4,
        f2.mono b4, hψ0, fun t ht _ => hg t (b3 (mem_ball_zero_iff.2 ht)), f3,
        image_subset_iff.2 s3⟩,
      f4⟩

/-- **near the base point of a slice, every map is quadratic-like over `Q`** -/
theorem ql_near {y : ℂ} {U Q : Set ℂ} {h₀ : Tan U} (S : Slice y U Q h₀) :
    ∀ᶠ h in 𝓝 h₀, QL (fn h) (cs (fn h) U Q) Q :=
  by
  obtain ⟨V, hV⟩ := S.src
  obtain ⟨⟨ψ₀, φ₀, a1, a2, -⟩, -, hc⟩ := id S.ql
  have hQU : closure Q ⊆ U := S.subQ
  obtain ⟨ψ, φ, R, hC, -⟩ := collar hV S.diskQ hQU (mem_unif a2) hc
  exact (hC.continued hV.isOpen hQU (fun _ _ => rfl) one_lt_two).mono fun h hh => hh.1

end MLC.Dh
