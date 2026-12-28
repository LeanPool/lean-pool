/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrB
public import LeanPool.MandelbrotLocalConnectivity.UzD
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.Uniqueness

/-! # Two lemmas for the existence of the straightening

`extend`: a holomorphic injective map `m` of a disk of radius `R > 1` into `|z| < ρ` has the same
restriction to the unit disk as `t ↦ Ω (c t)`, with `Ω` a quasiconformal homeomorphism of `ℂ` that
is the identity on `|z| ≥ ρ` (by the theorems of Słodkowski and Bers-Royden, in two steps).

`quad_of_fold`: an entire function whose fibres are `{v = w, v = -w}` for a homeomorphism `v` of
`ℂ` is a quadratic polynomial. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Str
open NoWanderingDomains
open Function (invFunOn)

/-! ## 1. Extension by holomorphic motions -/

/--
a holomorphic motion of a set in `|z| < ρ` extends to a quasiconformal homeomorphism that is the
identity on `|z| ≥ ρ`
-/
theorem mot_ext {D : Set ℂ} {F : ℂ → ℂ → ℂ} {ρ : ℝ} (h0 : ∀ a ∈ D, F 0 a = a)
    (hd : ∀ a ∈ D, DifferentiableOn ℂ (fun s => F s a) (ball 0 1))
    (hi : ∀ s ∈ ball (0 : ℂ) 1, InjOn (F s) D)
    (hb : ∀ s ∈ ball (0 : ℂ) 1, ∀ a ∈ D, ‖F s a‖ < ρ) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) :
    ∃ Ω : ℂ ≃ₜ ℂ,
      (∃ K, IsQCGeometric Ω K) ∧ (∀ a ∈ D, Ω a = F s a) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  classical
  have hS := Near.schottky Uz.planeUnif
  have hD : ∀ a ∈ D, ‖a‖ < ρ := fun a ha => by
    have := hb 0 (mem_ball_self one_pos) a ha; rwa [h0 a ha] at this
  have hM : Slod.IsMot (D ∪ {z | ρ ≤ ‖z‖}) fun s a => if ρ ≤ ‖a‖ then a else F s a :=
    by
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun s hs a ha b hb' e => ?_⟩
    · split_ifs with h
      · rfl
      · exact h0 a (ha.resolve_right h)
    · by_cases h : ρ ≤ ‖a‖
      · simp only [ite_eq_left h]; exact differentiableOn_const _
      · simp only [ite_eq_right h]; exact hd a (ha.resolve_right h)
    · split_ifs at e with h1 h2 h2
      · exact e
      · have := hb s hs b (hb'.resolve_right h2); rw [← e] at this;
        exact absurd this (not_lt.2 h1)
      · have := hb s hs a (ha.resolve_right h1); rw [e] at this;
        exact absurd this (not_lt.2 h2)
      · exact hi s hs (ha.resolve_right h1) (hb'.resolve_right h2) e
  obtain ⟨m, h1, h2, h3⟩ := Slod.slodkowski hS hM
  obtain ⟨b, -, hq⟩ := BersR.isQCAnalytic hS h1 h2 hs
  refine
    ⟨(BersR.isHomeomorph hS h1 h2 hs).homeomorph (m s), ⟨_, geometric hq⟩, fun a ha =>
      ?_, fun z hz => ?_⟩
  · exact (h3 s hs a (.inl ha)).trans (ite_eq_right (not_le.2 (hD a ha)))
  · exact (h3 s hs z (.inr hz)).trans (ite_eq_left hz)

variable {m : ℂ → ℂ} {R ρ : ℝ}

/-- step (B): from `t ↦ m (l t)` to `m` -/
lemma extend_scale (hR : 1 < R) (hm : DifferentiableOn ℂ m (ball 0 R))
    (hi : InjOn m (ball 0 R)) (hb : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ) {l : ℝ} (hl : 0 < l)
    (hl1 : l < 1) :
    ∃ Ω : ℂ ≃ₜ ℂ,
      (∃ K, IsQCGeometric Ω K) ∧
        (∀ t : ℂ, ‖t‖ < 1 → Ω (m (l * t)) = m t) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  set J := invFunOn m (ball 0 R) with hJ
  have hJm : ∀ t ∈ ball (0 : ℂ) R, J (m t) = t := fun t ht =>
    hi (Function.invFunOn_mem (mem_image_of_mem m ht)) ht
      (Function.invFunOn_eq (mem_image_of_mem m ht))
  set Λ := Real.log (R / l) with hΛ
  have hRl : 1 < R / l := (one_lt_div hl).2 (hl1.trans hR)
  have hΛ0 : 0 < Λ := Real.log_pos hRl
  have hll : Real.log (1 / l) < Λ :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hR hl)
  have hll0 : 0 < Real.log (1 / l) := Real.log_pos ((one_lt_div hl).2 hl1)
  have hlb : ∀ t : ℂ, ‖t‖ < 1 → (l : ℂ) * t ∈ ball (0 : ℂ) R := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hl.le];
    nlinarith [norm_nonneg t]
  have hmem :
    ∀ s ∈ ball (0 : ℂ) 1, ∀ t : ℂ, ‖t‖ < 1 → exp (s * Λ) * (l * t) ∈ ball (0 : ℂ) R :=
    fun s hs t ht =>
    by
    have h1 : ‖exp (s * Λ)‖ < R / l :=
      by
      rw [norm_exp, re_mul_ofReal, ← Real.exp_log (by positivity : 0 < R / l), ← hΛ]
      refine Real.exp_lt_exp.2 ?_
      have := (re_le_norm s).trans_lt (mem_ball_zero_iff.1 hs)
      nlinarith
    rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
    calc
      ‖exp (s * Λ)‖ * (l * ‖t‖) ≤ ‖exp (s * Λ)‖ * (l * 1) := by gcongr
      _ < R / l * (l * 1) := by gcongr
      _ = R := by field_simp
  have hs : ((Real.log (1 / l) / Λ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity), div_lt_one hΛ0];
    exact hll
  obtain ⟨Ω, h1, h2, h3⟩ :=
    mot_ext (D := (fun t => m (l * t)) '' ball 0 1) (F := fun s a => m (exp (s * Λ) * J a))
      (ρ := ρ)
      (by
        rintro _ ⟨t, ht, rfl⟩
        dsimp only
        rw [hJm _ (hlb t (mem_ball_zero_iff.1 ht)), zero_mul, Complex.exp_zero, one_mul])
      (by
        rintro _ ⟨t, ht, rfl⟩
        simp only [hJm _ (hlb t (mem_ball_zero_iff.1 ht))]
        exact hm.comp (by fun_prop) fun s hs => hmem s hs t (mem_ball_zero_iff.1 ht))
      (by
        rintro s hs _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
        simp only [hJm _ (hlb t (mem_ball_zero_iff.1 ht)),
          hJm _ (hlb t' (mem_ball_zero_iff.1 ht'))] at e
        dsimp only
        rw [mul_left_cancel₀ (exp_ne_zero _)
            (hi (hmem s hs t (mem_ball_zero_iff.1 ht))
              (hmem s hs t' (mem_ball_zero_iff.1 ht')) e)])
      (by
        rintro s hs _ ⟨t, ht, rfl⟩
        simp only [hJm _ (hlb t (mem_ball_zero_iff.1 ht))]
        exact hb _ (hmem s hs t (mem_ball_zero_iff.1 ht)))
      hs
  refine ⟨Ω, h1, fun t ht => ?_, h3⟩
  rw [h2 _ ⟨t, mem_ball_zero_iff.2 ht, rfl⟩]
  dsimp only
  have h4 : exp (((Real.log (1 / l) / Λ : ℝ) : ℂ) * Λ) = ((1 / l : ℝ) : ℂ) := by
    rw [← ofReal_mul, div_mul_cancel₀ _ hΛ0.ne', ← ofReal_exp, Real.exp_log (by positivity)]
  rw [hJm _ (hlb t ht), h4]
  congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast; field_simp

/-- step (A): from a linear map to `t ↦ m (l t)`, for a small `l` -/
lemma extend_linear (hR : 1 < R) (hm : DifferentiableOn ℂ m (ball 0 R))
    (hi : InjOn m (ball 0 R)) (hb : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ) :
    ∃ (l : ℝ) (Ω : ℂ ≃ₜ ℂ) (c : ℂ),
      0 < l ∧
        l < 1 ∧
          c ≠ 0 ∧
            ‖c‖ ≤ ρ ∧
              (∃ K, IsQCGeometric Ω K) ∧
                (∀ t : ℂ, ‖t‖ < 1 → Ω (c * t) = m (l * t)) ∧
                  ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  have hR0 : ball (0 : ℂ) R ∈ 𝓝 0 :=
    isOpen_ball.mem_nhds (mem_ball_self (by linarith))
  set k := dslope m 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 R) :=
    (differentiableOn_dslope hR0).2 hm
  have hkm : ∀ w, w * k w = m w - m 0 := fun w => by
    have := sub_smul_dslope m 0 w; rwa [sub_zero, smul_eq_mul] at this
  have hk0 : k 0 ≠ 0 := by
    rw [hk, dslope_same]
    exact Koebe.deriv_ne_zero_of_injOn isOpen_ball hm hi (mem_ball_self (by linarith))
  obtain ⟨K₀, hK₀⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hkd.continuousOn.mono (closedBall_subset_ball hR))).isBounded.exists_norm_le
  have hKk : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖k w‖ ≤ K₀ := fun w hw =>
    hK₀ _ (mem_image_of_mem k (mem_closedBall_zero_iff.2 hw))
  have hK₀0 : 0 ≤ K₀ := (norm_nonneg _).trans (hKk 0 (by simp))
  have hm0 : ‖m 0‖ < ρ := hb 0 (mem_ball_self (by linarith))
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hm0
  set δ := (ρ - ‖m 0‖) / (4 * ρ) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; linarith [norm_nonneg (m 0)]
  have hδm : δ * ρ = (ρ - ‖m 0‖) / 4 := by rw [hδ]; field_simp
  set l := min (1 / 2) ((ρ - ‖m 0‖) / (4 * (K₀ + 1))) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hl2 : l ≤ 1 / 2 := min_le_left _ _
  have hlK : l * (K₀ + 1) ≤ (ρ - ‖m 0‖) / 4 :=
    by
    have h1 : l ≤ (ρ - ‖m 0‖) / (4 * (K₀ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1; linarith
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  set d : ℂ := ((1 + δ : ℝ) : ℂ) with hd
  have hdn : ‖d‖ = 1 + δ := by rw [hd, norm_real, Real.norm_of_nonneg (by linarith)]
  have hd0 : d ≠ 0 := norm_pos_iff.1 (by rw [hdn]; linarith)
  have hsm : ∀ s ∈ ball (0 : ℂ) 1, ∀ t : ℂ, ‖t‖ < 1 → ‖d * s * (l * t)‖ ≤ 1 :=
    fun s hs t ht =>
    by
    rw [norm_mul, norm_mul, norm_mul, hdn, norm_real, Real.norm_of_nonneg hl0.le]
    have h1 := mem_ball_zero_iff.1 hs
    calc
      (1 + δ) * ‖s‖ * (l * ‖t‖) ≤ (1 + 1) * 1 * (1 / 2 * 1) := by gcongr
      _ = 1 := by norm_num
  have hbR : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  obtain ⟨n, hn⟩ :
    ∃ n : ℂ → ℂ → ℂ, ∀ s t, n s t = d * s * m 0 + l * t * k (d * s * (l * t)) :=
    ⟨_, fun s t => rfl⟩
  have hn1 : ∀ s t, d * s * n s t = (d * s) ^ 2 * m 0 + (m (d * s * (l * t)) - m 0) :=
    fun s t => by rw [hn, ← hkm]; ring
  have hnb : ∀ s ∈ ball (0 : ℂ) 1, ∀ t : ℂ, ‖t‖ < 1 → ‖n s t‖ < ρ := fun s hs t ht =>
    by
    have h1 := (mem_ball_zero_iff.1 hs).le
    have h2 := hKk _ (hsm s hs t ht)
    rw [hn]
    calc
      _ ≤ ‖d * s * m 0‖ + ‖l * t * k (d * s * (l * t))‖ := norm_add_le _ _
      _ = (1 + δ) * ‖s‖ * ‖m 0‖ + l * ‖t‖ * ‖k (d * s * (l * t))‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hdn, norm_real,
          Real.norm_of_nonneg hl0.le]
      _ ≤ (1 + δ) * 1 * ‖m 0‖ + l * 1 * K₀ := by gcongr
      _ < ρ := by nlinarith [mul_le_mul_of_nonneg_left hm0.le hδ0.le]
  have hni :
    ∀ s ∈ ball (0 : ℂ) 1, ∀ t t' : ℂ, ‖t‖ < 1 → ‖t'‖ < 1 → n s t = n s t' → t = t' :=
    fun s hs t t' ht ht' e =>
    by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [hn, hn] at e
      simp only [mul_zero, zero_mul, zero_add] at e
      exact mul_left_cancel₀ hlc (mul_right_cancel₀ hk0 e)
    · have h1 := hn1 s t
      rw [e, hn1] at h1
      have h2 :=
        hi (hbR (mem_closedBall_zero_iff.2 (hsm s hs t' ht')))
          (hbR (mem_closedBall_zero_iff.2 (hsm s hs t ht))) (by linear_combination h1)
      exact (mul_left_cancel₀ hlc (mul_left_cancel₀ (mul_ne_zero hd0 hs0) h2)).symm
  set c := l * k 0 with hc
  have hc0 : c ≠ 0 := mul_ne_zero hlc hk0
  have hn0 : ∀ t, n 0 t = c * t := fun t => by rw [hn]; simp [hc]; ring
  have hs1 : d⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, hdn]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨Ω, h1, h2, h3⟩ :=
    mot_ext (D := (fun t => c * t) '' ball 0 1) (F := fun s a => n s (a / c)) (ρ := ρ)
      (by
        rintro _ ⟨t, ht, rfl⟩
        dsimp only
        rw [mul_div_cancel_left₀ _ hc0, hn0])
      (by
        rintro _ ⟨t, ht, rfl⟩
        simp only [mul_div_cancel_left₀ _ hc0, hn]
        refine
          DifferentiableOn.add (by fun_prop)
            (DifferentiableOn.mul (by fun_prop)
              (hkd.comp (by fun_prop) fun s hs =>
                hbR (mem_closedBall_zero_iff.2 (hsm s hs t (mem_ball_zero_iff.1 ht))))))
      (by
        rintro s hs _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
        simp only [mul_div_cancel_left₀ _ hc0] at e
        dsimp only
        rw [hni s hs t t' (mem_ball_zero_iff.1 ht) (mem_ball_zero_iff.1 ht') e])
      (by
        rintro s hs _ ⟨t, ht, rfl⟩
        simp only [mul_div_cancel_left₀ _ hc0]
        exact hnb s hs t (mem_ball_zero_iff.1 ht))
      hs1
  refine ⟨l, Ω, c, hl0, by linarith, hc0, ?_, h1, fun t ht => ?_, h3⟩
  · refine le_of_forall_lt fun x hx => ?_
    rcases le_or_gt x 0 with hx0 | hx0
    · exact hx0.trans_lt hρ
    have hcn := norm_pos_iff.2 hc0
    have h4 :=
      hnb 0 (mem_ball_self one_pos) ((x / ‖c‖ : ℝ) : ℂ)
        (by
          rw [norm_real, Real.norm_of_nonneg (by positivity)]
          exact (div_lt_one hcn).2 hx)
    rwa [hn0, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      mul_div_cancel₀ _ hcn.ne'] at h4
  · rw [h2 _ ⟨t, mem_ball_zero_iff.2 ht, rfl⟩]
    dsimp only
    rw [mul_div_cancel_left₀ _ hc0, hn, mul_inv_cancel₀ hd0, one_mul, one_mul, hkm]; ring

/-- **extension to a quasiconformal homeomorphism of the plane** -/
theorem extend (hR : 1 < R) (hm : DifferentiableOn ℂ m (ball 0 R)) (hi : InjOn m (ball 0 R))
    (hb : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ) :
    ∃ (Ω : ℂ ≃ₜ ℂ) (c : ℂ),
      c ≠ 0 ∧
        ‖c‖ ≤ ρ ∧
          (∃ K, IsQCGeometric Ω K) ∧
            (∀ t : ℂ, ‖t‖ < 1 → Ω (c * t) = m t) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  obtain ⟨l, Ω₁, c, hl, hl1, hc, hcρ, ⟨K₁, q1⟩, a1, a2⟩ := extend_linear hR hm hi hb
  obtain ⟨Ω₂, ⟨K₂, q2⟩, b1, b2⟩ := extend_scale hR hm hi hb hl hl1
  refine ⟨Ω₁.trans Ω₂, c, hc, hcρ, ⟨_, q2.comp q1⟩, fun t ht => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, a1 t ht, b1 t ht]
  · rw [Homeomorph.trans_apply, a2 z hz, b2 z hz]

/-! ## 2. Entire functions that fold the plane -/

/-- `F` is differentiable at `p x` if `F ∘ p` is differentiable at `x` and `p' (x) ≠ 0` -/
lemma descend {F p : ℂ → ℂ} {x : ℂ} (hp : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ p z)
    (hp' : deriv p x ≠ 0) (h : DifferentiableAt ℂ (fun z => F (p z)) x) :
    DifferentiableAt ℂ F (p x) :=
  by
  have h1 : HasStrictDerivAt p (deriv p x) x :=
    (analyticAt_iff_eventually_differentiableAt.2 hp).hasStrictDerivAt
  have h2 := (h1.to_localInverse hp').hasDerivAt.differentiableAt
  have h3 : h1.localInverse p (deriv p x) x hp' (p x) = x :=
    (h1.eventually_left_inverse hp').self_of_nhds
  have h4 :
    DifferentiableAt ℂ (fun u => F (p (h1.localInverse p (deriv p x) x hp' u))) (p x) :=
    by
    refine DifferentiableAt.comp (p x) (g := fun z => F (p z)) ?_ h2
    rw [h3]; exact h
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_right_inverse hp'] with u hu
  rw [hu]

/--
a continuous `τ` with `P ∘ τ` differentiable at `x` is differentiable at `x`, if `P' (τ x) ≠ 0`
-/
lemma lift_diff {P τ : ℂ → ℂ} {x : ℂ} (hP : ∀ᶠ z in 𝓝 (τ x), DifferentiableAt ℂ P z)
    (hP' : deriv P (τ x) ≠ 0) (hτ : ContinuousAt τ x)
    (h : DifferentiableAt ℂ (fun z => P (τ z)) x) : DifferentiableAt ℂ τ x :=
  by
  have h1 : HasStrictDerivAt P (deriv P (τ x)) (τ x) :=
    (analyticAt_iff_eventually_differentiableAt.2 hP).hasStrictDerivAt
  have h2 := (h1.to_localInverse hP').hasDerivAt.differentiableAt
  have h4 :
    DifferentiableAt ℂ (fun u => h1.localInverse P (deriv P (τ x)) (τ x) hP' (P (τ u))) x :=
    DifferentiableAt.comp x (g := h1.localInverse P (deriv P (τ x)) (τ x) hP') h2 h
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [hτ.eventually (h1.eventually_left_inverse hP')] with u hu
  rw [hu]

/-- the open half plane about `p ≠ 0` -/
def HP (p : ℂ) : Set ℂ := {w | 0 < (w * (starRingEnd ℂ) p).re}

lemma HP_open (p : ℂ) : IsOpen (HP p) := isOpen_lt continuous_const (by fun_prop)

lemma mem_HP {p : ℂ} (hp : p ≠ 0) : p ∈ HP p := by
  change 0 < (p * (starRingEnd ℂ) p).re
  rw [mul_conj, ofReal_re]; exact normSq_pos.2 hp

lemma HP_neg {p w : ℂ} (hw : w ∈ HP p) : -w ∉ HP p := fun h => by
  have h1 : 0 < (w * (starRingEnd ℂ) p).re := hw
  have h2 : 0 < (-w * (starRingEnd ℂ) p).re := h
  rw [neg_mul, neg_re] at h2; linarith

lemma HP_inj (p : ℂ) : InjOn (fun w : ℂ => w ^ 2) (HP p) := fun a ha b hb e => by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exact h
  · rw [h] at ha; exact absurd ha (HP_neg hb)

/-- **an entire function that folds the plane as `z²` does is a quadratic polynomial** -/
theorem quad_of_fold {P : ℂ → ℂ} {v : ℂ ≃ₜ ℂ} (hc : Continuous P) (hd : ∀ ζ, ζ ≠ v.symm 0 →
    DifferentiableAt ℂ P ζ) (hf : ∀ ζ ζ', P ζ = P ζ' ↔ v ζ = v ζ' ∨ v ζ = -v ζ') :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ ζ, P ζ = a * (ζ - v.symm 0) ^ 2 + b := by
  set ζ₀ := v.symm 0 with hζ₀
  have hv0 : v ζ₀ = 0 := v.apply_symm_apply 0
  have hvne : ∀ {ζ}, ζ ≠ ζ₀ → v ζ ≠ 0 := fun {ζ} h h0 => h (v.injective (by rw [h0, hv0]))
  -- an isolated singularity is removable
  have rem : ∀ {F : ℂ → ℂ} {x : ℂ}, (∀ ζ, ζ ≠ x → DifferentiableAt ℂ F ζ) → ContinuousAt F x →
      Differentiable ℂ F := fun {F x} h1 h2 =>
    differentiableOn_univ.1 ((differentiableOn_compl_singleton_and_continuousAt_iff (c := x)
        univ_mem).1 ⟨fun ζ hζ => (h1 ζ hζ.2).differentiableWithinAt, h2⟩)
  have hP : Differentiable ℂ P := rem hd hc.continuousAt
  have hP' : ∀ {ζ}, ζ ≠ ζ₀ → deriv P ζ ≠ 0 := fun {ζ} h => by
    refine Koebe.deriv_ne_zero_of_injOn (U := v ⁻¹' HP (v ζ)) ((HP_open _).preimage v.continuous)
        hP.differentiableOn (fun a ha b hb e => ?_) (mem_HP (hvne h))
    rcases (hf a b).1 e with h1 | h1
    · exact v.injective h1
    · have ha' : v a ∈ HP (v ζ) := ha
      rw [h1] at ha'; exact absurd ha' (HP_neg hb)
  -- the involution
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ → ℂ, ∀ ζ, τ ζ = v.symm (-v ζ) := ⟨_, fun _ => rfl⟩
  have hτv : ∀ ζ, v (τ ζ) = -v ζ := fun ζ => by rw [hτ, v.apply_symm_apply]
  have hτc : Continuous τ := by rw [show τ = fun ζ => v.symm
        (-v ζ) from funext hτ]; exact v.symm.continuous.comp v.continuous.neg
  have hτ0 : τ ζ₀ = ζ₀ := by rw [hτ, hv0, neg_zero]
  have hττ : ∀ ζ, τ (τ ζ) = ζ := fun ζ => v.injective (by rw [hτv, hτv, neg_neg])
  have hPτ : ∀ ζ, P (τ ζ) = P ζ := fun ζ => (hf _ _).2 (.inr (hτv ζ))
  have hτd : Differentiable ℂ τ := rem (x := ζ₀) (fun ζ hζ => by
    have h1 : τ ζ ≠ ζ₀ := fun h => hζ (by rw [← hττ ζ, h, hτ0])
    exact lift_diff (.of_forall hP) (hP' h1) hτc.continuousAt (by simp only [hPτ]; exact hP ζ))
        hτc.continuousAt
  obtain ⟨α, β, hα, hαβ⟩ := eq_affine_of_differentiable_of_injective hτd
      (Function.LeftInverse.injective hττ)
  have hτa : ∀ ζ, τ ζ = 2 * ζ₀ - ζ := by
    have e0 := hττ 0
    have e1 := hττ 1
    have e2 := hτ0
    rw [hαβ] at e0 e1 e2
    dsimp only at e0 e1 e2
    have h1 : (α - 1) * (α + 1) = 0 := by linear_combination e1 - e0
    have h2 : α = -1 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exfalso
        have h3 : α = 1 := sub_eq_zero.1 h
        have h4 : β = 0 := by rw [h3] at e2; linear_combination e2
        have h5 := hτv (v.symm 1)
        rw [hαβ, h3, h4] at h5
        simp only [one_mul, add_zero, v.apply_symm_apply] at h5
        norm_num at h5
      · linear_combination h
    intro ζ
    rw [hαβ]; dsimp only
    rw [h2] at e2 ⊢
    linear_combination e2
  -- descend to `x²`
  have hsq : ∀ u : ℂ, ∃ s : ℂ, s ^ 2 = u := fun u => IsAlgClosed.exists_pow_nat_eq u two_pos
  choose sq hsq using hsq
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℂ, ∀ u, r u = P (ζ₀ + sq u) := ⟨_, fun _ => rfl⟩
  have hrP : ∀ x : ℂ, r (x ^ 2) = P (ζ₀ + x) := fun x => by
    rw [hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq (x ^ 2)) with h | h
    · rw [h]
    · rw [h, ← hPτ, hτa]; congr 1; ring
  have hrd : Differentiable ℂ r := by
    refine rem (x := 0) (fun u hu => ?_) ?_
    · have h1 : sq u ≠ 0 := fun h => hu (by rw [← hsq u, h]; norm_num)
      have h2 : DifferentiableAt ℂ r ((fun x : ℂ => x ^ 2) (sq u)) := descend (F := r) (p :=
          fun x => x ^ 2) (.of_forall fun z => by fun_prop) (by simpa using h1) (by
        simp only [hrP]; exact (hP _).comp _ (by fun_prop))
      dsimp only at h2
      rwa [hsq] at h2
    · have h1 : Tendsto sq (𝓝 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h2 : ∀ u, ‖sq u‖ = Real.sqrt ‖u‖ := fun u => by rw [← hsq u, norm_pow, hsq u,
            Real.sqrt_sq (norm_nonneg _)]
        simp only [h2]
        have h3 : Continuous fun u : ℂ => Real.sqrt ‖u‖ := by fun_prop
        simpa using h3.tendsto 0
      have h2 : sq 0 = 0 := by have := hsq 0; simpa using this
      have h3 : Tendsto r (𝓝 0) (𝓝 (P (ζ₀ + 0))) := by
        rw [show r = fun u => P (ζ₀ + sq u) from funext hr]
        exact (hP.continuous.tendsto _).comp (h1.const_add ζ₀)
      rw [ContinuousAt, hr 0, h2]; exact h3
  have hri : Function.Injective r := fun u u' e => by
    rw [hr, hr, hf] at e
    have h1 : sq u = sq u' ∨ sq u = -sq u' := by
      rcases e with h | h
      · exact .inl (add_left_cancel (v.injective h))
      · rw [← hτv, hτa] at h; exact .inr (by linear_combination v.injective h)
    rw [← hsq u, ← hsq u']; exact sq_eq_sq_iff_eq_or_eq_neg.2 h1
  obtain ⟨a, b, ha, hab⟩ := eq_affine_of_differentiable_of_injective hrd hri
  refine ⟨a, b, ha, fun ζ => ?_⟩
  have h1 := hrP (ζ - ζ₀)
  rw [add_sub_cancel, hab] at h1
  exact h1.symm

end MLC.Str
