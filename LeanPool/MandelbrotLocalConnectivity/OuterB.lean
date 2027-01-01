/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmLoop

/-!
# The outer boundary of a union of balls, and the Jordan domain `P₀`, [Jas26b, Lemma 11.4 and p. 57]

This file proves the hypothesis `ArmLoop.OuterBoundary`, and derives the hypothesis
`ArmLoop.Rays.IsCap` and the plane topology in `ArmLoop.Rays.Portrait` from
textbook theorems.

| paper | here |
|---|---|
| p. 57, outer boundary and its length | `outer_balls`, `outerBoundary` |
| Lemma 11.4, "`P₀` is a Jordan domain" | `exists_isCap`, `Two.P₀_eq` |
| Sectors of Section 11.3 | `Two.sec_ray`, `Two.sec_log`, `order_of`, `portrait_of` |
| Proposition 11.6 with these hypotheses discharged | `prop_11_6` |

The paper chooses the radii generically, so that there are no tangencies and no triple points.
This is not needed: `outerBoundary` takes all radii equal to `R`.
The circles are finitely many analytic closed curves; two of them agree near a point or meet in
finitely many points. A walk along the boundary of the outer
region that does not turn back closes up to a simple loop. Its winding number jumps by one across
each arc (`jump`), so it is `± 1` on `V`. The Jordan curve
theorem is not used. Tangent circles may give cusps, which `PwSmooth` allows.

Hypotheses. `outerBoundary` has none. ACCEPTED: `JordanRiemann` (new here; Jordan, Riemann,
Carathéodory), `ArmLoop.JordanIndex`, `Cusp.Uniformization`, and the
fields of `Dyn` and `Rays` marked so. NEW: `PortraitNew` ([Jas26b, Lemma 5.2]), `Rays.Input`
([Jas26b, Propositions 9.5(a), 10.7, Lemma 9.3(a)]), and the
fields of `Dyn` marked so. That these structures describe the center is not proved here. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.OuterB
open MLC.ArmLoop MLC.Cusp

section PartJump

/-! ## 1. The winding number jumps by one across an arc -/

lemma wind_int {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {q : ℂ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ q) : ∃ n : ℤ, wind J q = n :=
  by
  obtain ⟨L, h1, h2⟩ := exists_log_path hJ hq
  have h3 := wind_eq h1 h2
  have h4 : exp (L 1) = exp (L 0) := by rw [h2 1 (by simp), h2 0 (by simp), h01]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
  refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (h3.symm.trans ?_)⟩
  rw [hn]; ring

/-- the difference quotient of a holomorphic function is jointly continuous -/
lemma dslope_cont {Q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : DifferentiableOn ℂ Q O)
    {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) :
    ContinuousAt (fun z : ℂ × ℂ => dslope Q z.1 z.2) (x, y) :=
  by
  rcases eq_or_ne y x with rfl | hne
  · have hs := (hQ.analyticAt (hO.mem_nhds hy)).hasStrictDerivAt
    have hdc : ContinuousAt (deriv Q) y :=
      (hQ.analyticAt (hO.mem_nhds hy)).deriv.continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := hs.hasStrictFDerivAt.isLittleO.def (half_pos hε)
    have h2 :=
      (hdc.comp (f := Prod.fst) (x := (y, y)) continuousAt_fst).eventually
        (Metric.ball_mem_nhds _ hε)
    filter_upwards [h1, h2] with z h1 h2
    simp only [dslope_same]
    rcases eq_or_ne z.2 z.1 with h | h
    · rw [h, dslope_same]; exact h2
    · rw [dslope_of_ne _ h, slope_def_field, dist_eq_norm]
      have h3 : z.1 - z.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have h3' : z.2 - z.1 ≠ 0 := sub_ne_zero.2 h
      have h4 :
        (Q z.2 - Q z.1) / (z.2 - z.1) - deriv Q y =
          (Q z.1 - Q z.2 - (z.1 - z.2) • deriv Q y) / (z.1 - z.2) :=
        by rw [smul_eq_mul]; field_simp; ring
      have h1 : ‖Q z.1 - Q z.2 - (z.1 - z.2) • deriv Q y‖ ≤ ε / 2 * ‖z.1 - z.2‖ := by
        simpa using h1
      rw [h4, norm_div]
      refine
        lt_of_le_of_lt (div_le_of_le_mul₀ (norm_nonneg _) (half_pos hε).le h1)
          (half_lt_self hε)
  · have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 (x, y), z.2 ≠ z.1 :=
      by
      have : IsOpen {z : ℂ × ℂ | z.2 ≠ z.1} := isOpen_ne_fun continuous_snd continuous_fst
      exact this.mem_nhds hne
    have hc : ContinuousAt (fun z : ℂ × ℂ => (Q z.2 - Q z.1) / (z.2 - z.1)) (x, y) :=
      by
      refine ContinuousAt.div₀ (ContinuousAt.sub ?_ ?_) (by fun_prop) (sub_ne_zero.2 hne)
      · exact
          ContinuousAt.comp (f := Prod.snd) (x := (x, y))
            (hQ.continuousOn.continuousAt (hO.mem_nhds hy)) continuousAt_snd
      · exact
          ContinuousAt.comp (f := Prod.fst) (x := (x, y))
            (hQ.continuousOn.continuousAt (hO.mem_nhds hx)) continuousAt_fst
    refine hc.congr (h1.mono fun z hz => ?_)
    simp only
    rw [dslope_of_ne _ hz, slope_def_field]

lemma dslope_ne {Q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : DifferentiableOn ℂ Q O)
    (hi : InjOn Q O) {x y : ℂ} (hx : x ∈ O) (hy : y ∈ O) : dslope Q x y ≠ 0 :=
  by
  rcases eq_or_ne y x with rfl | hne
  · rw [dslope_same]; exact Koebe.deriv_ne_zero_of_injOn hO hQ hi hy
  · rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun h => hne (hi hy hx h)) (sub_ne_zero.2 hne)

lemma log_small {r : ℂ} (h : ‖r - 1‖ ≤ 1 / 100) : ‖log r‖ ≤ 1 / 50 ∧ r ∈ slitPlane := by
  have h1 := norm_log_one_add_half_le_self (z := r - 1) (by linarith)
  rw [add_sub_cancel] at h1
  refine ⟨by linarith, ?_⟩
  have := mem_slitPlane_of_norm_lt_one (z := r - 1) (by linarith)
  rwa [add_sub_cancel] at this

/-- two logarithms of a function that is near `1` on an interval -/
lemma incr_small {Λ r : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hΛ : ContinuousOn Λ (Icc a b))
    (hr : ContinuousOn r (Icc a b)) (he : ∀ t ∈ Icc a b, exp (Λ t) = r t)
    (h1 : ∀ t ∈ Icc a b, ‖r t - 1‖ ≤ 1 / 100) : ‖Λ b - Λ a‖ ≤ 1 / 25 :=
  by
  have hs := fun t ht => log_small (h1 t ht)
  have h2 : ContinuousOn (fun t => log (r t)) (Icc a b) := hr.clog fun t ht => (hs t ht).2
  have h3 :=
    log_unique isPreconnected_Icc hΛ h2
      (fun t ht => by rw [he t ht, exp_log (slitPlane_ne_zero (hs t ht).2)])
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith [(hs a (left_mem_Icc.2 hab)).1, (hs b (right_mem_Icc.2 hab)).1]

/-- the argument along a segment of the imaginary axis -/
lemma exp_arctan {η y : ℝ} (hη : 0 < η) :
    exp ((π - 2 * Real.arctan (y / η) : ℝ) * I) = (y * I - η) / (y * I + η) :=
  by
  set T := Real.arctan (y / η) with hT
  have hc := Real.cos_arctan_pos (y / η)
  have hs : Real.sin T * η = y * Real.cos T :=
    by
    have := Real.tan_arctan (y / η)
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hη.ne'] at this
    exact this
  have hne : (y * I + η : ℂ) ≠ 0 := fun h => hη.ne' (by simpa using congrArg re h)
  rw [eq_div_iff hne, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_two_mul', Real.sin_two_mul]
  have hq := Real.sin_sq_add_cos_sq T
  have hcne : Real.cos T ≠ 0 := hc.ne'
  have hy : y = Real.sin T * η / Real.cos T := by rw [eq_div_iff hcne]; exact hs.symm
  have g1 : -(Real.cos T ^ 2 - Real.sin T ^ 2) * η - 2 * Real.sin T * Real.cos T * y = -η :=
    by rw [hy]; field_simp; linear_combination -hq
  have g2 : -(Real.cos T ^ 2 - Real.sin T ^ 2) * y + 2 * Real.sin T * Real.cos T * η = y :=
    by rw [hy]; field_simp; linear_combination Real.sin T * hq
  have g1' := congrArg (fun x : ℝ => (x : ℂ)) g1
  have g2' := congrArg (fun x : ℝ => (x : ℂ)) g2
  push_cast at g1' g2' ⊢
  linear_combination g1' + I * g2' + 2 * sin (T : ℂ) * cos (T : ℂ) * y * I_sq

theorem jump {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {Q : ℂ → ℂ} {δ δ' : ℝ}
    (hδ : 0 < δ) (hδ' : δ < δ')
    (hQ : DifferentiableOn ℂ Q (ball 0 δ')) (hQi : InjOn Q (ball 0 δ')) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁)
        (h12 : t₁ < t₂) (h1 : t₂ ≤ 1)
    {y : ℝ → ℝ} (hy : ContinuousOn y (Icc t₁ t₂)) (hy1 : y t₁ = -δ) (hy2 : y t₂ = δ)
        (hyb : ∀ t ∈ Icc t₁ t₂, |y t| ≤ δ)
    (hJy : ∀ t ∈ Icc t₁ t₂, J t = Q (y t * I)) (hoff : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → J t ≠
        Q 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ Q η ∧ J t ≠ Q (-η)) ∧ wind J (Q (-η))
        - wind J (Q η) = 1 := by
  have hOo : IsOpen (ball (0 : ℂ) δ') := isOpen_ball
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) δ' := mem_ball_self (by linarith)
  have hsub : Icc t₁ t₂ ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
  have hQ0 : ContinuousAt Q 0 := hQ.continuousOn.continuousAt (hOo.mem_nhds h00)
  -- the rest of the curve is far from `Q 0`
  obtain ⟨d, hd, hfar⟩ : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → d ≤ ‖J t - Q 0‖ := by
    have hK : IsCompact (Icc (0 : ℝ) 1 \ Ioo t₁ t₂) := isCompact_Icc.diff isOpen_Ioo
    obtain ⟨t, ht, hm⟩ := hK.exists_isMinOn ⟨0, by simp, fun h => by linarith [h.1]⟩
      ((hJ.mono sdiff_subset).sub (continuousOn_const (c := Q 0))).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hoff t ht.1 ht.2)), fun s hs hs' => hm ⟨hs, hs'⟩⟩
  have hc0 : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝 0) (𝓝 0) :=
    by simpa using continuous_ofReal.tendsto 0
  have hcn : Tendsto (fun η : ℝ => (-η : ℂ)) (𝓝 0) (𝓝 0) := by have := hc0.neg; rwa [neg_zero]
      at this
  have e1 : ∀ᶠ η : ℝ in 𝓝 0, ‖Q η - Q 0‖ < d / 1000 := by
    have := (hQ0.tendsto.comp hc0).eventually (Metric.ball_mem_nhds _ (show 0 < d / 1000 by
        positivity))
    simpa [dist_eq_norm] using this
  have e2 : ∀ᶠ η : ℝ in 𝓝 0, ‖Q (-η) - Q 0‖ < d / 1000 := by
    have := (hQ0.tendsto.comp hcn).eventually (Metric.ball_mem_nhds _ (show 0 < d / 1000 by
        positivity))
    simpa [dist_eq_norm] using this
  have e3 : ∀ᶠ η : ℝ in 𝓝 0, |η| < δ' := by
    have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < δ' by
        rw [abs_zero]; linarith)); exact this
  -- the quotient on the arc
  have hyO : ∀ s ∈ Icc (-δ) δ, (s * I : ℂ) ∈ ball (0 : ℂ) δ' := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real]
    exact (abs_le.2 hs).trans_lt hδ'
  have e4 : ∀ᶠ η : ℝ in 𝓝 0, ∀ s ∈ Icc (-δ) δ, ‖dslope Q (s * I) η / dslope Q (s * I) (-η)
      - 1‖ < 1 / 100 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have g1 : ContinuousAt (fun z : ℝ × ℝ => dslope Q (z.2 * I) z.1) (0, s) := by
      have := dslope_cont hOo hQ (hyO s hs) h00
      exact ContinuousAt.comp_of_eq (f := fun z : ℝ × ℝ => ((z.2 * I : ℂ), (z.1 : ℂ)))
          this (by fun_prop) (by simp)
    have g2 : ContinuousAt (fun z : ℝ × ℝ => dslope Q (z.2 * I) (-z.1)) (0, s) := by
      have := dslope_cont hOo hQ (hyO s hs) h00
      exact ContinuousAt.comp_of_eq (f := fun z : ℝ × ℝ => ((z.2 * I : ℂ), (-z.1 : ℂ)))
          this (by fun_prop) (by simp)
    have hne := dslope_ne hOo hQ hQi (hyO s hs) h00
    have g3 := (g1.div₀ g2 (by simpa using hne)).sub (continuousAt_const (y := (1 : ℂ)))
    have g4 := g3.norm.tendsto
    have e0 : ‖dslope Q (s * I) ((0 : ℝ) : ℂ) / dslope Q (s * I) (-((0 : ℝ) : ℂ)) - 1‖ = 0 :=
        by rw [ofReal_zero, neg_zero, div_self hne]; simp
    have g5 : Tendsto (fun z : ℝ × ℝ => ‖dslope Q (z.2 * I) z.1 / dslope Q (z.2 * I) (-z.1) - 1‖)
        (𝓝 (0, s)) (𝓝 0) :=
      g4.trans (le_of_eq (congrArg 𝓝 e0))
    exact g5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))
  have e5 : ∀ᶠ η : ℝ in 𝓝[>] 0, π / 2 - 1 / 100 < Real.arctan (δ / η) := by
    have h2 : Tendsto (fun η : ℝ => δ / η) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
    have h3 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
    exact h3.eventually (lt_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
      nhdsWithin_le_nhds e4, e5, self_mem_nhdsWithin]
    with η e1 e2 e3 e4 e5 hη
  have hη : 0 < η := hη
  have hηO : (η : ℂ) ∈ ball (0 : ℂ) δ' := by rw [mem_ball_zero_iff, norm_real]; exact e3
  have hηO' : (-η : ℂ) ∈ ball (0 : ℂ) δ' := by rw [mem_ball_zero_iff, norm_neg, norm_real]; exact e3
  have hyI : ∀ t ∈ Icc t₁ t₂, y t ∈ Icc (-δ) δ := fun t ht => abs_le.1 (hyb t ht)
  have hoff2 : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ Q η ∧ J t ≠ Q (-η) := fun t ht => by
    by_cases h : t ∈ Ioo t₁ t₂
    · have ht' := Ioo_subset_Icc_self h
      rw [hJy t ht']
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hη.ne (by simpa using congrArg re (hQi (hyO _ (hyI t ht')) hηO h))
      · exact hη.ne' (by simpa using congrArg re (hQi (hyO _ (hyI t ht')) hηO' h))
    · have h2 := hfar t ht h
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;> rw [h3] at h2 <;> linarith
  refine ⟨hoff2, ?_⟩
  obtain ⟨L, l1, l2⟩ := exists_log_path hJ fun t ht => (hoff2 t ht).1
  obtain ⟨L', l1', l2'⟩ := exists_log_path hJ fun t ht => (hoff2 t ht).2
  have w1 := wind_eq l1 l2
  have w2 := wind_eq l1' l2'
  obtain ⟨m, hm⟩ := wind_int hJ h01 fun t ht => (hoff2 t ht).1
  obtain ⟨m', hm'⟩ := wind_int hJ h01 fun t ht => (hoff2 t ht).2
  set Λ : ℝ → ℂ := fun t => L t - L' t with hΛ
  set r : ℝ → ℂ := fun t => (J t - Q η) / (J t - Q (-η)) with hr
  have hΛc : ContinuousOn Λ (Icc 0 1) := l1.sub l1'
  have hrc : ContinuousOn r (Icc 0 1) := (hJ.sub continuousOn_const).div₀ (hJ.sub
      continuousOn_const) fun t ht => sub_ne_zero.2 (hoff2 t ht).2
  have hΛe : ∀ t ∈ Icc (0 : ℝ) 1, exp (Λ t) = r t := fun t ht => by simp only [hΛ, hr]; rw [exp_sub,
    l2 t ht, l2' t ht]
  have hrs : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo t₁ t₂ → ‖r t - 1‖ ≤ 1 / 100 := fun t ht h => by
    have h2 := hfar t ht h
    have h3 : r t - 1 = (Q (-η) - Q η) / (J t - Q (-η)) := by
      have := sub_ne_zero.2 (hoff2 t ht).2
      simp only [hr]; field_simp; ring
    have h4 : ‖Q (-η) - Q η‖ ≤ d / 500 := by
      have : Q (-η) - Q η = (Q (-η) - Q 0) - (Q η - Q 0) := by ring
      rw [this]; refine (norm_sub_le _ _).trans ?_; linarith
    have h5 : d / 2 ≤ ‖J t - Q (-η)‖ := by
      have : J t - Q 0 = (J t - Q (-η)) + (Q (-η) - Q 0) := by ring
      rw [this] at h2; have := norm_add_le (J t - Q (-η)) (Q (-η) - Q 0); linarith
    rw [h3, norm_div, div_le_iff₀ (by linarith)]; linarith
  have i1 := incr_small h0 (hΛc.mono (Icc_subset_Icc le_rfl (by linarith))) (hrc.mono
      (Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht => hΛe t ⟨ht.1, by linarith [ht.2]⟩) fun t ht => hrs t ⟨ht.1, by linarith [ht.2]⟩
        fun h => by linarith [h.1, ht.2]
  have i3 := incr_small h1 (hΛc.mono (Icc_subset_Icc (by linarith) le_rfl)) (hrc.mono
      (Icc_subset_Icc (by linarith) le_rfl))
    (fun t ht => hΛe t ⟨by linarith [ht.1], ht.2⟩) fun t ht => hrs t ⟨by linarith [ht.1], ht.2⟩
        fun h => by linarith [h.2, ht.1]
  -- the arc
  set k : ℝ → ℂ := fun t => dslope Q (y t * I) η / dslope Q (y t * I) (-η) with hk
  have hrk : ∀ t ∈ Icc t₁ t₂, r t = exp ((π - 2 * Real.arctan (y t / η) : ℝ) * I) * k t :=
      fun t ht => by
    rw [exp_arctan hη]
    have hyt := hyO _ (hyI t ht)
    have n1 : (η : ℂ) ≠ y t * I := fun h => hη.ne' (by simpa using congrArg re h)
    have n2 : (-η : ℂ) ≠ y t * I := fun h => hη.ne' (by simpa using congrArg re h)
    have n3 := sub_ne_zero.2 (hoff2 t (hsub ht)).2
    rw [hJy t ht] at n3
    simp only [hr, hk]
    rw [dslope_of_ne _ n1, dslope_of_ne _ n2, slope_def_field, slope_def_field, hJy t ht]
    have n1' := sub_ne_zero.2 n1
    have n2' := sub_ne_zero.2 n2
    have n4 : (y t * I + η : ℂ) ≠ 0 := fun h => n2' (by linear_combination -h)
    have n5 : Q (-η) - Q (y t * I) ≠ 0 := fun h => n3 (by linear_combination -h)
    field_simp
    ring
  have hAc : ContinuousOn (fun t => ((π - 2 * Real.arctan (y t / η) : ℝ) * I : ℂ)) (Icc t₁ t₂) := by
    refine (continuous_ofReal.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul
        ?_))).mul continuousOn_const
    exact Real.continuous_arctan.comp_continuousOn (hy.div_const η)
  have hkc : ContinuousOn k (Icc t₁ t₂) := by
    have : ContinuousOn (fun t => r t / exp ((π - 2 * Real.arctan (y t / η) : ℝ) * I)) (Icc t₁ t₂)
        :=
      (hrc.mono hsub).div₀ hAc.cexp fun t _ => exp_ne_zero _
    refine this.congr fun t ht => ?_
    simp only []; rw [hrk t ht, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have i2 := incr_small (Λ := fun t => Λ t - (π - 2 * Real.arctan (y t / η) : ℝ) * I)
      h12.le ((hΛc.mono hsub).sub hAc) hkc
    (fun t ht => by rw [exp_sub, hΛe t (hsub ht), hrk t ht, mul_div_cancel_left₀ _ (exp_ne_zero
        _)]) fun t ht => (e4 _ (hyI t ht)).le
  simp only [hy1, hy2, neg_div, Real.arctan_neg] at i2
  have htot : ‖(Λ 1 - Λ 0) + 2 * π * I‖ < 1 := by
    have h2 : (Λ 1 - Λ 0) + 2 * π * I = (Λ 1 - Λ t₂) + ((Λ t₂ - (π - 2 * Real.arctan (δ / η) : ℝ)
        * I) - (Λ t₁ - (π - 2 * -Real.arctan (δ / η) : ℝ) * I))
        + (Λ t₁ - Λ 0) + ((4 * (π / 2 - Real.arctan (δ / η)) : ℝ) : ℂ) * I := by push_cast; ring
    have h3 : ‖((4 * (π / 2 - Real.arctan (δ / η)) : ℝ) : ℂ) * I‖ ≤ 1 / 25 := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by
          linarith [Real.arctan_lt_pi_div_two (δ / η)])]
      linarith
    rw [h2]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
        le_rfl)) le_rfl) ?_
    linarith
  have h2 : (Λ 1 - Λ 0) + 2 * π * I = ((2 * π * (m - m' + 1 : ℤ) : ℝ) : ℂ) * I := by
    simp only [hΛ]
    push_cast; rw [← hm, ← hm']; linear_combination w1 - w2
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos
      Real.two_pi_pos] at htot
  have h3 : |((m - m' + 1 : ℤ) : ℝ)| < 1 := by
    have := Real.pi_gt_three
    have h5 := abs_nonneg ((m - m' + 1 : ℤ) : ℝ)
    nlinarith
  have h4 : m - m' + 1 = 0 := by
    have : |m - m' + 1| < 1 := by exact_mod_cast h3
    rwa [Int.abs_lt_one_iff] at this
  rw [hm, hm']
  have : (m' : ℂ) - m = ((m' - m : ℤ) : ℂ) := by push_cast; ring
  rw [this, show m' - m = 1 by omega]; simp

/-- the outside of a disk is connected -/
lemma far_conn {R : ℝ} (hR : 0 < R) : IsConnected {z : ℂ | R < ‖z‖} :=
  by
  have : {z : ℂ | R < ‖z‖} = exp '' {z | Real.log R < z.re} :=
    by
    ext z; constructor
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      exact ⟨log z, by
        rw [mem_ofPred_eq, log_re]
        exact Real.log_lt_log hR (show R < ‖z‖ from hz), exp_log hz0⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, norm_exp]; exact (Real.log_lt_iff_lt_exp hR).1 hw
  rw [this]
  have h1 : IsConnected {z : ℂ | Real.log R < z.re} :=
    ⟨⟨(Real.log R + 1 : ℝ),
        show Real.log R < ((Real.log R + 1 : ℝ) : ℂ).re by rw [ofReal_re]; linarith⟩,
      (convex_halfSpace_re_gt _).isPreconnected⟩
  exact h1.image _ continuous_exp.continuousOn

lemma wind_far {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {R : ℝ}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) : wind J z = 0 :=
  by
  have hz0 : z ≠ 0 := fun h => by
    have := hR 0 (by simp)
    rw [h, norm_zero] at hz
    linarith [norm_nonneg (J 0)]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - J t / z ∈ slitPlane := fun t ht =>
    by
    have h1 : ‖-(J t / z)‖ < 1 := by
      rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hz0)]; linarith [hR t ht]
    have := mem_slitPlane_of_norm_lt_one h1; rwa [← sub_eq_add_neg] at this
  have h1 : ContinuousOn (fun t => log (-z) + log (1 - J t / z)) (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_const.sub (hJ.div_const z)).clog hs)
  have h2 :=
    wind_eq h1 (q := z) (J := J) fun t ht => by
      rw [exp_add, exp_log (neg_ne_zero.2 hz0), exp_log (slitPlane_ne_zero (hs t ht))];
      field_simp; ring
  simp only [h01, sub_self] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left two_pi_I_ne_zero

end PartJump

section PartGraph

/-! ## 2. The outer boundary of a domain that is bounded by finitely many analytic closed curves -/

/-- the parameter `θ` of the curve `i` belongs to a multiple point of the curves `θ ↦ q i (θ i)` -/
def Dbl {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) (θ : ℝ) : Prop :=
  ∃ (j : ι) (θ' : ℝ), q i (θ * I) = q j (θ' * I) ∧ ¬ (i = j ∧ ∃ n : ℤ, θ' = θ + n * (2 * π))

/--
Finitely many closed curves `θ ↦ q i (θ i)` of period `2π`, where `q i` is holomorphic and locally
injective near the imaginary axis, with
finitely many multiple points, and a bounded domain `V` whose boundary lies on the curves and that
contains the points `q i z`, `Re z < 0`.
-/
structure Sys {ι : Type*} (q : ι → ℂ → ℂ) (ε : ℝ) (V : Set ℂ) : Prop where
  pos : 0 < ε
  diff : ∀ i, DifferentiableOn ℂ (q i) {z | z.re < ε}
  dne : ∀ i z, z.re < ε → deriv (q i) z ≠ 0
  inn : ∀ i z, z.re < 0 → q i z ∈ V
  op : IsOpen V
  conn : IsPreconnected V
  bdd : Bornology.IsBounded V
  front : ∀ z ∈ frontier V, ∃ i, ∃ θ : ℝ, z = q i (θ * I)
  per : ∀ i (θ : ℝ), q i ((θ + 2 * π : ℝ) * I) = q i (θ * I)
  fin : ∀ i, {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ Dbl q i θ}.Finite

/-- a square about `θ i` -/
def Bx (θ δ : ℝ) : Set ℂ := {z | |z.re| < δ ∧ |z.im - θ| < δ}

lemma Bx_open (θ δ : ℝ) : IsOpen (Bx θ δ) := by
  have h1 : IsOpen {z : ℂ | |z.re| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {z : ℂ | |z.im - θ| < δ} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma Bx_mono {θ δ δ' : ℝ} (h : δ ≤ δ') : Bx θ δ ⊆ Bx θ δ' := fun _ hz =>
  ⟨hz.1.trans_le h, hz.2.trans_le h⟩

lemma axis_mem {θ θ' δ : ℝ} : (θ' * I : ℂ) ∈ Bx θ δ ↔ 0 < δ ∧ |θ' - θ| < δ := by simp [Bx]

lemma Bx_convex (θ δ : ℝ) : Convex ℝ (Bx θ δ) :=
  by
  have : Bx θ δ = re ⁻¹' Ioo (-δ) δ ∩ im ⁻¹' Ioo (θ - δ) (θ + δ) :=
    by
    ext z; simp only [Bx, abs_lt, mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [this]
  exact
    ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

omit H in
lemma isO : IsOpen {z : ℂ | z.re < ε} := isOpen_lt continuous_re continuous_const

lemma strict (i : ι) {z : ℂ} (hz : z.re < ε) : HasStrictDerivAt (q i) (deriv (q i) z) z :=
  ((H.diff i).analyticAt (isO.mem_nhds hz)).hasStrictDerivAt

lemma ax (θ : ℝ) : (θ * I : ℂ).re < ε := by simpa using H.pos

lemma cont (i : ι) {z : ℂ} (hz : z.re < ε) : ContinuousAt (q i) z :=
  (H.strict i hz).hasDerivAt.continuousAt

lemma c_cont (i : ι) : Continuous fun θ : ℝ => q i (θ * I) := continuous_iff_continuousAt.2 fun θ =>
  ContinuousAt.comp (f := fun θ : ℝ => (θ * I : ℂ)) (H.cont i (H.ax θ)) (by fun_prop)

omit H in
lemma Bx_re {θ δ : ℝ} (hδ : δ ≤ ε) {z : ℂ} (hz : z ∈ Bx θ δ) : z.re < ε :=
  (le_abs_self _).trans_lt (hz.1.trans_le hδ)

lemma box_open (i : ι) {S : Set ℂ} (hS : IsOpen S) (hSε : ∀ z ∈ S, z.re < ε) :
    IsOpen (q i '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← (H.strict i (hSε z hz)).map_nhds_eq (H.dne i z (hSε z hz))]
  exact image_mem_map (hS.mem_nhds hz)

lemma exists_box {θ : ℝ} {U : Set ℂ} (hU : U ∈ 𝓝 (θ * I : ℂ)) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ Bx θ δ ⊆ U :=
  by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min (r / 2) ε, lt_min (half_pos hr) H.pos, min_le_right _ _, fun z hz => h ?_⟩
  rw [mem_ball, dist_eq_norm]
  have h1 := Complex.norm_le_abs_re_add_abs_im (z - θ * I)
  have h2 := hz.1.trans_le (min_le_left _ _)
  have h3 := hz.2.trans_le (min_le_left _ _)
  simp at h1; linarith

lemma box_inj (i : ι) (θ : ℝ) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ InjOn (q i) (Bx θ δ) :=
  by
  have h1 :=
    ((H.strict i (H.ax θ)).hasStrictFDerivAt_equiv
        (H.dne i _ (H.ax θ))).eventually_left_inverse
  obtain ⟨δ, h2, h3, h4⟩ := H.exists_box h1
  exact ⟨δ, h2, h3, fun x hx y hy hxy => by rw [← h4 hx, ← h4 hy, hxy]⟩

/-- small squares are mapped off a closed set that does not contain the point -/
lemma box_avoid (i : ι) (θ : ℝ) {A : Set ℂ} (hA : IsClosed A) (h : q i (θ * I) ∉ A) :
    ∃ δ, 0 < δ ∧ ∀ z ∈ Bx θ δ, q i z ∉ A :=
  by
  obtain ⟨δ, h1, -, h2⟩ :=
    H.exists_box ((H.cont i (H.ax θ)).preimage_mem_nhds (hA.isOpen_compl.mem_nhds h))
  exact ⟨δ, h1, fun z hz => h2 hz⟩

lemma per_int (i : ι) (n : ℤ) (θ : ℝ) : q i ((θ + n * (2 * π) : ℝ) * I) = q i (θ * I) := by
  induction n using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih => rw [← ih θ, ← H.per i (θ + (n : ℤ) * (2 * π))]; congr 3; push_cast; ring
  | pred n ih => rw [← ih θ, ← H.per i]; congr 3; push_cast; ring

/-- parameters in `[0, 2π)` -/
lemma repr (i : ι) (θ : ℝ) : ∃ θ' ∈ Ico (0 : ℝ) (2 * π), q i (θ * I) = q i (θ' * I) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
  rw [zsmul_eq_mul, zero_add] at hn
  exact ⟨_, hn, (H.per_int i n θ).symm⟩

/-! ### The outer component -/

lemma c_mem (i : ι) (θ : ℝ) : q i (θ * I) ∈ closure V := by
  have h1 : Tendsto (fun x : ℝ => q i (x + θ * I)) (𝓝[<] 0) (𝓝 (q i (θ * I))) := by
    have h2 : Tendsto (fun x : ℝ => (x + θ * I : ℂ)) (𝓝 0) (𝓝 (θ * I)) := by
      have := (show Continuous fun x : ℝ => (x + θ * I : ℂ) by fun_prop).tendsto 0; simpa using this
    exact (H.cont i (H.ax θ)).tendsto.comp (h2.mono_left nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact H.inn i _ (by simpa using hx)

end Sys

lemma far_unbdd {R : ℝ} {S : Set ℂ} (h : {z : ℂ | R < ‖z‖} ⊆ S) : ¬Bornology.IsBounded S :=
  fun hb => by
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have h1 := hM ((|R| + |M| + 1 : ℝ) : ℂ) (h (by
    rw [mem_ofPred_eq, norm_real, Real.norm_of_nonneg (by positivity)];
          linarith [le_abs_self R, abs_nonneg M]))
  rw [norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_abs_self M, abs_nonneg R]

/-- the outer region of a bounded set is a component of the complement -/
lemma outer_spec {V : Set ℂ} (hb : Bornology.IsBounded V) :
    IsOpen (outer V) ∧
      IsConnected (outer V) ∧
        ¬Bornology.IsBounded (outer V) ∧
          Disjoint (closure V) (outer V) ∧ frontier (outer V) ⊆ closure V :=
  by
  obtain ⟨R, hR0, hR⟩ := hb.closure.exists_pos_norm_le
  have hfar : {z : ℂ | R < ‖z‖} ⊆ (closure V)ᶜ := fun z hz h =>
    absurd (hR z h) (not_le.2 hz)
  obtain ⟨x₀, hx₀⟩ := (far_conn hR0).1
  have hAo : IsOpen (closure V)ᶜ := isClosed_closure.isOpen_compl
  have hfO : {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn (closure V)ᶜ x₀ :=
    (far_conn hR0).2.subset_connectedComponentIn hx₀ hfar
  have he : outer V = connectedComponentIn (closure V)ᶜ x₀ :=
    by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have : ∃ y ∈ connectedComponentIn (closure V)ᶜ z, R < ‖y‖ := by
        by_contra! h; exact h2 (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)
      obtain ⟨y, hy, hyR⟩ := this
      rw [connectedComponentIn_eq (hfO hyR), ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn h1
    · intro hz
      refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
      rw [← connectedComponentIn_eq hz]; exact far_unbdd hfO
  have hop : IsOpen (outer V) := by rw [he]; exact hAo.connectedComponentIn
  refine
    ⟨hop, ?_, by rw [he]; exact far_unbdd hfO, disjoint_left.2 fun z hz hz' => hz'.1 hz,
      fun z hz => ?_⟩
  · rw [he]; exact ⟨⟨x₀, hfO hx₀⟩, isPreconnected_connectedComponentIn⟩
  · by_contra h
    have h1 : z ∉ outer V := by rw [frontier, hop.interior_eq] at hz; exact hz.2
    obtain ⟨y, hy, hy'⟩ :=
      mem_closure_iff.1 (frontier_subset_closure hz) _ (hAo.connectedComponentIn (x := z))
        (mem_connectedComponentIn h)
    apply h1
    rw [he] at hy' ⊢
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn h

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

lemma oo : IsOpen (outer V) := (outer_spec H.bdd).1

lemma L_not {z : ℂ} (hz : z ∈ frontier (outer V)) : z ∉ outer V := by
  rw [frontier, H.oo.interior_eq] at hz; exact hz.2

lemma L_of {z : ℂ} (h1 : z ∈ closure (outer V)) (h2 : z ∉ outer V) : z ∈ frontier (outer V) := by
  rw [frontier, H.oo.interior_eq]; exact ⟨h1, h2⟩

lemma c_not (i : ι) (θ : ℝ) : q i (θ * I) ∉ outer V :=
  disjoint_left.1 (outer_spec H.bdd).2.2.2.1 (H.c_mem i θ)

lemma V_not {z : ℂ} (hz : z ∈ V) : z ∉ closure (outer V) :=
  disjoint_left.1
    ((disjoint_left.2 fun _ h h' =>
          disjoint_left.1 (outer_spec H.bdd).2.2.2.1 (subset_closure h) h').closure_right
      H.op)
    hz

lemma L_K {z : ℂ} (hz : z ∈ frontier (outer V)) :
    ∃ i, ∃ θ ∈ Ico (0 : ℝ) (2 * π), z = q i (θ * I) :=
  by
  obtain ⟨i, θ, rfl⟩ := H.front z (by
    rw [frontier, H.op.interior_eq];
        exact
          ⟨(outer_spec H.bdd).2.2.2.2 hz, fun h => H.V_not h (frontier_subset_closure hz)⟩)
  obtain ⟨θ', h1, h2⟩ := H.repr i θ
  exact ⟨i, θ', h1, h2⟩

lemma meet {i : ι} {θ δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hL : q i (θ * I) ∈ frontier (outer V)) : ∃ z ∈ Bx θ δ, q i z ∈ outer V :=
  by
  obtain ⟨_, ⟨z, hz, rfl⟩, ho⟩ :=
    mem_closure_iff.1 (frontier_subset_closure hL) _
      (H.box_open i (Bx_open θ δ) fun z hz => Bx_re hδε hz)
      ⟨_, axis_mem.2 ⟨hδ, by simpa using hδ⟩, rfl⟩
  exact ⟨z, hz, ho⟩

/--
if the curves meet a small square only in the axis, the outer side of the square lies in the outer
region
-/
lemma side_out {i : ι} {θ δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hK : ∀ z ∈ Bx θ δ, q i z ∈ frontier (outer V) → z.re = 0)
    (hL : q i (θ * I) ∈ frontier (outer V)) : ∀ z ∈ Bx θ δ, 0 < z.re → q i z ∈ outer V :=
  by
  have hmem : (θ * I : ℂ) ∈ Bx θ δ := axis_mem.2 ⟨hδ, by simpa using hδ⟩
  have hre := fun z (hz : z ∈ Bx θ δ) => Bx_re hδε hz
  obtain ⟨z₀, hz₀, ho⟩ := H.meet hδ hδε hL
  have hz₀re : 0 < z₀.re :=
    by
    rcases lt_trichotomy z₀.re 0 with h | h | h
    · exact absurd (subset_closure ho) (H.V_not (H.inn i _ h))
    · have : z₀ = (z₀.im : ℂ) * I := Complex.ext (by simp [h]) (by simp)
      rw [this] at ho; exact absurd ho (H.c_not i _)
    · exact h
  have hc : IsPreconnected (q i '' (Bx θ δ ∩ {z | 0 < z.re})) :=
    ((Bx_convex θ δ).inter (convex_halfSpace_re_gt 0)).isPreconnected.image _ fun z hz =>
      (H.cont i (hre z hz.1)).continuousWithinAt
  have :=
    sub_of_frontier hc H.oo ⟨_, ⟨z₀, ⟨hz₀, hz₀re⟩, rfl⟩, ho⟩
      (by
        rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ hf
        exact (ne_of_gt hz') (hK z hz hf))
  exact fun z hz hz' => this ⟨z, ⟨hz, hz'⟩, rfl⟩

/--
at a point of the outer boundary there are points of the outer boundary off a given side of the
curve
-/
lemma slit {i : ι} {θ δ s : ℝ} (hs : s = 1 ∨ s = -1) (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hL : q i (θ * I) ∈ frontier (outer V)) :
    ∃ z ∈ Bx θ δ, q i z ∈ frontier (outer V) ∧ ¬(z.re = 0 ∧ 0 ≤ s * (z.im - θ)) :=
  by
  by_contra! hcon
  have hmem : (θ * I : ℂ) ∈ Bx θ δ := axis_mem.2 ⟨hδ, by simpa using hδ⟩
  have hre := fun z (hz : z ∈ Bx θ δ) => Bx_re hδε hz
  obtain ⟨z₀, hz₀, ho⟩ := H.meet hδ hδε hL
  set A := Bx θ δ ∩ {z | z.re < 0} with hA
  set B := Bx θ δ ∩ {z | 0 < z.re} with hB
  set D := Bx θ δ ∩ {z | s * (z.im - θ) < 0} with hD
  have cA : IsPreconnected A :=
    ((Bx_convex θ δ).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have cB : IsPreconnected B :=
    ((Bx_convex θ δ).inter (convex_halfSpace_re_gt 0)).isPreconnected
  have cD : IsPreconnected D :=
    by
    refine ((Bx_convex θ δ).inter ?_).isPreconnected
    rcases hs with rfl | rfl
    · convert convex_halfSpace_im_lt θ using 1; ext z; simp
    · convert convex_halfSpace_im_gt θ using 1; ext z; simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpt :
    ∀ x : ℝ, |x| < δ → (⟨x, θ - s * (δ / 2)⟩ : ℂ) ∈ Bx θ δ ∩ {z | s * (z.im - θ) < 0} :=
    fun x hx => by
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · simp only [sub_sub_cancel_left, abs_neg, abs_mul, hsa, one_mul];
      rw [abs_of_pos (by linarith)]; linarith
    · simp only [mem_ofPred_eq, sub_sub_cancel_left]; nlinarith
  have hd2 : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have cAD : IsPreconnected (A ∪ D) :=
    cA.union ⟨-(δ / 2), θ - s * (δ / 2)⟩ ⟨(hpt _ (by rwa [abs_neg])).1, by simpa using hδ⟩
      (hpt _ (by rwa [abs_neg])) cD
  have cW : IsPreconnected (A ∪ D ∪ B) :=
    cAD.union ⟨δ / 2, θ - s * (δ / 2)⟩ (Or.inr (hpt _ hd2))
      ⟨(hpt _ hd2).1, by simpa using hδ⟩ cB
  have hWB : A ∪ D ∪ B ⊆ Bx θ δ :=
    union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
  have hcW := cW.image (q i) fun z hz => (H.cont i (hre z (hWB hz))).continuousWithinAt
  have hz₀W : z₀ ∈ A ∪ D ∪ B :=
    by
    rcases lt_trichotomy z₀.re 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hz₀, h⟩)
    · have : z₀ = (z₀.im : ℂ) * I := Complex.ext (by simp [h]) (by simp)
      rw [this] at ho; exact absurd ho (H.c_not i _)
    · exact Or.inr ⟨hz₀, h⟩
  have h1 :=
    sub_of_frontier hcW H.oo ⟨_, ⟨z₀, hz₀W, rfl⟩, ho⟩
      (by
        rintro _ ⟨z, hz, rfl⟩ hf
        obtain ⟨h1, h2⟩ := hcon z (hWB hz) hf
        rcases hz with (hz | hz) | hz
        · exact hz.2.ne h1
        · exact absurd h2 (not_le.2 hz.2)
        · exact (ne_of_gt hz.2) h1)
  have h2 : (⟨-(δ / 2), θ - s * (δ / 2)⟩ : ℂ) ∈ A :=
    ⟨(hpt _ (by rwa [abs_neg])).1, by simpa using hδ⟩
  exact H.V_not (H.inn i _ h2.2) (subset_closure (h1 ⟨_, Or.inl (Or.inl h2), rfl⟩))

end Sys

end PartGraph

section PartWalk

/-- the parameters of the multiple points, with `0` and `2π` -/
noncomputable def T₀ {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) : Set ℝ :=
  {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ Dbl q i θ} ∪ {0, 2 * π}

/-- the vertices: with the midpoints -/
noncomputable def T₁ {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) : Set ℝ :=
  T₀ q i ∪ image2 (fun a b => (a + b) / 2) (T₀ q i) (T₀ q i)

/-- the interval `[a, b]` is an edge of the curve `i` -/
structure IsE {ι : Type*} (q : ι → ℂ → ℂ) (i : ι) (a b : ℝ) : Prop where
  ha : a ∈ T₁ q i
  hb : b ∈ T₁ q i
  lt : a < b
  no : ∀ θ ∈ Ioo a b, θ ∉ T₁ q i

lemma Dbl.symm' {ι : Type*} {q : ι → ℂ → ℂ} {i j : ι} {θ θ' : ℝ} (h : q i (θ * I) = q j (θ' * I))
    (h' : ¬ (i = j ∧ ∃ n : ℤ, θ' = θ + n * (2 * π))) : Dbl q i θ ∧ Dbl q j θ' :=
  ⟨⟨j, θ', h, h'⟩, i, θ, h.symm, fun ⟨e, n, hn⟩ => h' ⟨e.symm, -n, by rw [hn]; push_cast; ring⟩⟩

lemma T₀_sub {ι : Type*} {q : ι → ℂ → ℂ} {i : ι} {θ : ℝ} (h : θ ∈ T₀ q i) : θ ∈ Icc 0 (2 * π) := by
  have := Real.two_pi_pos
  rcases h with h | h | h
  · exact h.1
  · rw [h]; exact ⟨le_rfl, this.le⟩
  · rw [h]; exact ⟨this.le, le_rfl⟩

lemma T₁_sub {ι : Type*} {q : ι → ℂ → ℂ} {i : ι} {θ : ℝ} (h : θ ∈ T₁ q i) : θ ∈ Icc 0 (2 * π) := by
  rcases h with h | ⟨a, ha, b, hb, rfl⟩
  · exact T₀_sub h
  · have h1 := T₀_sub ha; have h2 := T₀_sub hb
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

namespace IsE
variable {ι : Type*} {q : ι → ℂ → ℂ} {i j : ι} {a b a' b' : ℝ}

lemma sub (h : IsE q i a b) : Icc a b ⊆ Icc 0 (2 * π) :=
  Icc_subset_Icc (T₁_sub h.ha).1 (T₁_sub h.hb).2

lemma congr (h : IsE q i a b) {θ θ' : ℝ} (hθ : θ ∈ Icc a b) (hθ' : θ' ∈ Icc a b) {n : ℤ}
    (hn : θ' = θ + n * (2 * π)) : θ' = θ ∨ (a = 0 ∧ b = 2 * π) :=
  by
  have h1 := h.sub hθ; have h2 := h.sub hθ'
  have h3 := h.sub (left_mem_Icc.2 h.lt.le); have h4 := h.sub (right_mem_Icc.2 h.lt.le)
  have hp := Real.two_pi_pos
  have a1 : (-2 : ℝ) < n := by by_contra! hc; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have a2 : (n : ℝ) < 2 := by by_contra! hc; nlinarith [h1.1, h1.2, h2.1, h2.2]
  have b1 : -2 < n := by exact_mod_cast a1
  have b2 : n < 2 := by exact_mod_cast a2
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · right; push_cast at hn
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h1.1, h1.2, h2.1, h2.2, h3.1, h4.2]
  · left; simpa using hn
  · right; push_cast at hn
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h1.1, h1.2, h2.1, h2.2, h3.1, h4.2]

lemma not_both (h : IsE q i a b) (ha : a ∈ T₀ q i) (hb : b ∈ T₀ q i) : False :=
  h.no ((a + b) / 2) ⟨by linarith [h.lt], by linarith [h.lt]⟩ (Or.inr ⟨a, ha, b, hb, rfl⟩)

lemma inj (h : IsE q i a b) : InjOn (fun θ : ℝ => q i (θ * I)) (Icc a b) :=
  by
  have key : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, θ < θ' → q i (θ * I) ≠ q i (θ' * I) :=
    fun θ hθ θ' hθ' hlt he =>
    by
    by_cases hc : i = i ∧ ∃ n : ℤ, θ' = θ + n * (2 * π)
    · obtain ⟨-, n, hn⟩ := hc
      rcases h.congr hθ hθ' hn with h1 | ⟨h1, h2⟩
      · exact hlt.ne' h1
      · exact h.not_both (Or.inr (by simp [h1])) (Or.inr (by simp [h2]))
    · obtain ⟨d1, d2⟩ := Dbl.symm' he hc
      have e1 : θ ∈ T₀ q i := Or.inl ⟨h.sub hθ, d1⟩
      have e2 : θ' ∈ T₀ q i := Or.inl ⟨h.sub hθ', d2⟩
      have f1 : θ = a := by
        by_contra hne
        exact h.no θ ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne), hlt.trans_le hθ'.2⟩ (Or.inl e1)
      have f2 : θ' = b := by
        by_contra hne; exact h.no θ' ⟨hθ.1.trans_lt hlt, lt_of_le_of_ne hθ'.2 hne⟩ (Or.inl e2)
      exact h.not_both (f1 ▸ e1) (f2 ▸ e2)
  intro θ hθ θ' hθ' he
  rcases lt_trichotomy θ θ' with h1 | h1 | h1
  · exact absurd he (key θ hθ θ' hθ' h1)
  · exact h1
  · exact absurd he.symm (key θ' hθ' θ hθ h1)

lemma simple (h : IsE q i a b) {θ : ℝ} (hθ : θ ∈ Ioo a b) : ¬ Dbl q i θ := fun hd =>
  h.no θ hθ (Or.inl (Or.inl ⟨h.sub (Ioo_subset_Icc_self hθ), hd⟩))

/-- an interior point of an edge lies on no other curve or edge -/
lemma param (h : IsE q i a b) {θ θ' : ℝ} (hθ : θ ∈ Ioo a b) (hθ' : θ' ∈ Icc 0 (2 * π))
    (he : q i (θ * I) = q j (θ' * I)) : i = j ∧ θ' = θ :=
  by
  by_contra hcon
  refine h.simple hθ ⟨j, θ', he, fun ⟨h1, n, hn⟩ => hcon ⟨h1, ?_⟩⟩
  have h3 := T₁_sub h.ha; have h4 := T₁_sub h.hb
  have hp := Real.two_pi_pos
  have a1 : (-1 : ℝ) < n := by by_contra! hc; nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h3.1, h4.2]
  have a2 : (n : ℝ) < 1 := by
    by_contra! hc
    nlinarith [hθ.1, hθ.2, hθ'.1, hθ'.2, h3.1, h4.2]
  have b1 : -1 < n := by exact_mod_cast a1
  have b2 : n < 1 := by exact_mod_cast a2
  obtain rfl : n = 0 := by omega
  simpa using hn

lemma eq (h : IsE q i a b) (h' : IsE q j a' b') {θ θ' : ℝ} (hθ : θ ∈ Ioo a b)
    (hθ' : θ' ∈ Icc a' b') (he : q i (θ * I) = q j (θ' * I)) :
    i = j ∧ a = a' ∧ b = b' ∧ θ' = θ :=
  by
  obtain ⟨rfl, rfl⟩ := h.param hθ (h'.sub hθ') he
  have h1 : a' < θ' := lt_of_le_of_ne hθ'.1 fun e => h.no θ' hθ (e ▸ h'.ha)
  have h2 : θ' < b' := lt_of_le_of_ne hθ'.2 fun e => h.no θ' hθ (e ▸ h'.hb)
  refine ⟨rfl, ?_, ?_, rfl⟩
  · rcases lt_trichotomy a a' with h3 | h3 | h3
    · exact absurd h'.ha (h.no a' ⟨h3, h1.trans hθ.2⟩)
    · exact h3
    · exact absurd h.ha (h'.no a ⟨h3, hθ.1.trans h2⟩)
  · rcases lt_trichotomy b b' with h3 | h3 | h3
    · exact absurd h.hb (h'.no b ⟨h1.trans hθ.2, h3⟩)
    · exact h3
    · exact absurd h'.hb (h.no b' ⟨hθ.1.trans h2, h3⟩)

end IsE

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} (H : Sys q ε V)
include H

lemma T₀_fin (i : ι) : (T₀ q i).Finite := (H.fin i).union (by simp)
lemma T₁_fin (i : ι) : (T₁ q i).Finite := (H.T₀_fin i).union ((H.T₀_fin i).image2 _ (H.T₀_fin i))

/-- each point of `[0, 2π]` lies in an edge -/
lemma exists_edge (i : ι) {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) :
    ∃ a b, IsE q i a b ∧ θ ∈ Ico a b :=
  by
  have hf := H.T₁_fin i
  have h0 : (0 : ℝ) ∈ T₁ q i := Or.inl (Or.inr (by simp))
  have h1 : (2 * π : ℝ) ∈ T₁ q i := Or.inl (Or.inr (by simp))
  obtain ⟨a, ⟨ha, ha'⟩, hamax⟩ :=
    (hf.subset (inter_subset_left (t := Iic θ))).exists_maximal ⟨0, h0, hθ.1⟩
  obtain ⟨b, ⟨hb, hb'⟩, hbmin⟩ :=
    (hf.subset (inter_subset_left (t := Ioi θ))).exists_minimal ⟨_, h1, hθ.2⟩
  have ha' : a ≤ θ := ha'
  have hb' : θ < b := hb'
  refine ⟨a, b, ⟨ha, hb, ha'.trans_lt hb', fun x hx hxT => ?_⟩, ha', hb'⟩
  rcases le_or_gt x θ with h | h
  · exact absurd (hamax ⟨hxT, h⟩ hx.1.le) (not_le.2 hx.1)
  · exact absurd (hbmin ⟨hxT, h⟩ hx.2.le) (not_le.2 hx.2)

/-- near an interior point of an edge the curves consist of the edge -/
lemma iso [Finite ι] {i : ι} {a b θ : ℝ} (h : IsE q i a b) (hθ : θ ∈ Ioo a b) :
    ∃ δ,
      0 < δ ∧
        δ ≤ ε ∧
          InjOn (q i) (Bx θ δ) ∧
            ∀ z ∈ Bx θ δ, ∀ (j : ι) (θ' : ℝ), q i z = q j (θ' * I) → z.re = 0 :=
  by
  obtain ⟨δ₀, h1, h2, h3⟩ := H.box_inj i θ
  set A : Set ℂ :=
    (⋃ j : ι,
      (fun x : ℝ => q j (x * I)) '' {x | x ∈ Icc 0 (2 * π) ∧ ¬(j = i ∧ |x - θ| < δ₀)}) with
    hA
  have hAc : IsClosed A :=
    by
    refine isClosed_iUnion_of_finite fun j => (IsCompact.image ?_ (H.c_cont j)).isClosed
    have :
      {x : ℝ | x ∈ Icc 0 (2 * π) ∧ ¬(j = i ∧ |x - θ| < δ₀)} =
        Icc 0 (2 * π) ∩ {x | ¬(j = i ∧ |x - θ| < δ₀)} :=
      rfl
    rw [this]
    refine isCompact_Icc.inter_right ?_
    by_cases hj : j = i
    · simp only [hj, true_and, not_lt]; exact isClosed_le continuous_const (by fun_prop)
    · simp [hj]
  have hvA : q i (θ * I) ∉ A := fun hm =>
    by
    obtain ⟨j, x, ⟨hx, hx'⟩, he⟩ := mem_iUnion.1 hm
    obtain ⟨h4, h5⟩ := h.param hθ hx he.symm
    exact hx' ⟨h4.symm, by rw [h5]; simpa using h1⟩
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i θ hAc hvA
  refine
    ⟨min δ₀ δ₁, lt_min h1 h4, (min_le_left _ _).trans h2,
      h3.mono (Bx_mono (min_le_left _ _)), fun z hz j θ' he => ?_⟩
  obtain ⟨x, hx, hx'⟩ := H.repr j θ'
  have h6 := h5 z (Bx_mono (min_le_right _ _) hz)
  have h7 : j = i ∧ |x - θ| < δ₀ := by
    by_contra hcon
    exact
      h6
        (mem_iUnion.2
          ⟨j, x, ⟨Ico_subset_Icc_self hx, hcon⟩, by simp only []; rw [← hx', he]⟩)
  obtain ⟨rfl, h8⟩ := h7
  have := h3 (Bx_mono (min_le_left _ _) hz) (axis_mem.2 ⟨h1, h8⟩) (he.trans hx')
  rw [this]; simp

/-- an edge that meets the outer boundary in an interior point lies in it -/
lemma edge_sub [Finite ι] {i : ι} {a b θ : ℝ} (h : IsE q i a b) (hθ : θ ∈ Ioo a b)
    (hL : q i (θ * I) ∈ frontier (outer V)) :
    ∀ x ∈ Icc a b, q i (x * I) ∈ frontier (outer V) :=
  by
  set c : ℝ → ℂ := fun x => q i (x * I) with hc
  have hcc : Continuous c := H.c_cont i
  have hcl : IsClosed (c ⁻¹' frontier (outer V)) := isClosed_frontier.preimage hcc
  have hop :
    ∀ x ∈ Ioo a b, c x ∈ frontier (outer V) → ∀ᶠ y in 𝓝 x, c y ∈ frontier (outer V) :=
    fun x hx hxL => by
    obtain ⟨δ, h1, h2, h3, h4⟩ := H.iso h hx
    have hs :=
      H.side_out h1 h2
        (fun z hz hz' => by obtain ⟨j, θ', -, h5⟩ := H.L_K hz'; exact h4 z hz j θ' h5) hxL
    filter_upwards [Metric.ball_mem_nhds x h1] with y hy
    rw [mem_ball, Real.dist_eq] at hy
    refine H.L_of ?_ (H.c_not i y)
    have h6 : Tendsto (fun t : ℝ => q i (t + y * I)) (𝓝[>] 0) (𝓝 (c y)) :=
      by
      have h7 : Tendsto (fun t : ℝ => (t + y * I : ℂ)) (𝓝 0) (𝓝 (y * I)) := by
        have := (show Continuous fun t : ℝ => (t + y * I : ℂ) by fun_prop).tendsto 0;
        simpa using this
      exact (H.cont i (H.ax y)).tendsto.comp (h7.mono_left nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto h6 ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    refine hs _ ⟨?_, ?_⟩ ?_
    · simpa [abs_of_pos ht.1] using ht.2
    · simpa using hy
    · simpa using ht.1
  have hO : IsOpen (Ioo a b ∩ c ⁻¹' frontier (outer V)) :=
    isOpen_iff_mem_nhds.2 fun x hx => inter_mem (isOpen_Ioo.mem_nhds hx.1) (hop x hx.1 hx.2)
  have hsub : Ioo a b ⊆ c ⁻¹' frontier (outer V) :=
    by
    have :=
      isPreconnected_Ioo.subset_left_of_subset_union (s := Ioo a b) hO hcl.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' hx.2)
        (fun x hx => by
          by_cases hx' : c x ∈ frontier (outer V)
          · exact Or.inl ⟨hx, hx'⟩
          · exact Or.inr hx')
        ⟨θ, hθ, hθ, hL⟩
    exact fun x hx => (this hx).2
  have := closure_minimal hsub hcl
  rwa [closure_Ioo h.lt.ne] at this

/-! ### The walk -/

/-- a directed edge in the outer boundary -/
def IsD (V : Set ℂ) (q : ι → ℂ → ℂ) (i : ι) (x y : ℝ) : Prop :=
  (IsE q i x y ∨ IsE q i y x) ∧ ∀ θ ∈ uIcc x y, q i (θ * I) ∈ frontier (outer V)

omit H in
lemma IsD.symm {i : ι} {x y : ℝ} (h : IsD V q i x y) : IsD V q i y x :=
  ⟨h.1.symm, by rw [uIcc_comm]; exact h.2⟩

/-- the vertices are finite in number -/
lemma vert_fin [Finite ι] : {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)}.Finite :=
  by
  have :
    {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)} =
      ⋃ i, (fun θ : ℝ => q i (θ * I)) '' T₁ q i :=
    by
    ext v; simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    exact exists_congr fun i => exists_congr fun θ => and_congr_right fun _ => eq_comm
  rw [this]; exact finite_iUnion fun i => (H.T₁_fin i).image _

/-- at a vertex on the outer boundary there is an edge in the outer boundary off a given side of a
curve -/
lemma next₀ [Finite ι] {i : ι} {θ s : ℝ} (hs : s = 1 ∨ s = -1) (hL : q i (θ * I) ∈ frontier (outer
    V)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (j : ι) (a b x : ℝ), IsE q j a b ∧ x ∈ Ioo a b ∧ q i (θ * I) ∈ (fun x : ℝ => q j (x * I))
        '' Icc a b ∧
      (∀ x ∈ Icc a b, q j (x * I) ∈ frontier (outer V)) ∧ ∃ z ∈ Bx θ δ₀, q i z = q j (x * I)
          ∧ ¬ (z.re = 0 ∧ 0 ≤ s * (z.im - θ)) := by
  set v := q i (θ * I) with hv
  -- the vertices and edges that do not contain `v`
  set A : Set ℂ := ({v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)} \ {v}) ∪
    ⋃ j : ι, ⋃ e ∈ {e : ℝ × ℝ | IsE q j e.1 e.2 ∧ v ∉ (fun x : ℝ => q j (x * I)) '' Icc e.1 e.2},
        (fun x : ℝ => q j (x * I)) '' Icc e.1 e.2 with hA
  have hAc : IsClosed A := by
    refine (H.vert_fin.subset sdiff_subset).isClosed.union (isClosed_iUnion_of_finite fun j =>
        Set.Finite.isClosed_biUnion ?_ fun e _ =>
      (isCompact_Icc.image (H.c_cont j)).isClosed)
    exact ((H.T₁_fin j).prod (H.T₁_fin j)).subset fun e he => ⟨he.1.ha, he.1.hb⟩
  have hvA : v ∉ A := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨e, he, h⟩ := mem_iUnion₂.1 h
      exact he.2 h
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i θ hAc hvA
  obtain ⟨δ₂, h6, h7, h8⟩ := H.box_inj i θ
  obtain ⟨z, hz, hzL, hzs⟩ := H.slit (δ := min (min δ₀ δ₁) δ₂) hs (lt_min (lt_min hδ₀ h4) h6)
      ((min_le_right _ _).trans h7) hL
  have hz0 := Bx_mono ((min_le_left _ _).trans (min_le_left _ _)) hz
  have hz1 := h5 z (Bx_mono ((min_le_left _ _).trans (min_le_right _ _)) hz)
  obtain ⟨j, x, hx, hzx⟩ := H.L_K hzL
  obtain ⟨a, b, hE, hab⟩ := H.exists_edge j hx
  have hzv : q i z ≠ v := fun h => hzs (by
    rw [h8 (Bx_mono (min_le_right _ _) hz) (axis_mem.2 ⟨h6, by simpa using h6⟩) h]; simp)
  have hxa : a < x := lt_of_le_of_ne hab.1 fun e => hz1 (Or.inl ⟨⟨j, x, e ▸ hE.ha, hzx⟩, hzv⟩)
  have hve : v ∈ (fun x : ℝ => q j (x * I)) '' Icc a b := by
    by_contra hcon
    exact hz1 (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨(a, b), ⟨hE, hcon⟩, x, Ico_subset_Icc_self
        hab, hzx.symm⟩⟩))
  exact ⟨j, a, b, x, hE, ⟨hxa, hab.2⟩, hve, H.edge_sub hE ⟨hxa, hab.2⟩ (hzx ▸ hzL), z, hz0, hzx,
      hzs⟩

/-- there is a directed edge in the outer boundary -/
lemma exists_d [Finite ι] [Nonempty ι] : ∃ i x y, IsD V q i x y := by
  obtain ⟨-, h2, h3, h4, -⟩ := outer_spec H.bdd
  have hne : (frontier (outer V)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨h2.1, fun h => ?_⟩
    rw [h, disjoint_univ, closure_empty_iff] at h4
    have := H.inn (Classical.arbitrary ι) (-1) (by simp)
    rw [h4] at this; exact this
  obtain ⟨v, hv⟩ := hne
  obtain ⟨i, θ, -, rfl⟩ := H.L_K hv
  obtain ⟨j, a, b, x, hE, -, -, h5, -⟩ := H.next₀ (s := 1) (Or.inl rfl) hv one_pos
  exact ⟨j, a, b, Or.inl hE, by rwa [uIcc_of_le hE.lt.le]⟩

/-- **the walk goes on**: at the end of a directed edge there is another one -/
lemma next [Finite ι] {i : ι} {x y : ℝ} (h : IsD V q i x y) : ∃ j x' y', IsD V q j x' y' ∧ q j (x'
    * I) = q i (y * I) ∧ ¬ (j = i ∧ x' = y ∧ y' = x) := by
  have hxy : x ≠ y := by rcases h.1 with h | h; exacts [h.lt.ne, h.lt.ne']
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ∈ uIcc x y, 0 ≤ s * (t - y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨-1, Or.inr rfl, fun t ht => by rw [uIcc_of_le h.le] at ht; linarith [ht.2]⟩
    · exact ⟨1, Or.inl rfl, fun t ht => by rw [uIcc_of_ge h.le] at ht; linarith [ht.1]⟩
  have hyL := h.2 y right_mem_uIcc
  obtain ⟨δ₀, h1, h2, h3⟩ := H.box_inj i y
  -- the far part of the edge
  have hinj : InjOn (fun θ : ℝ => q i (θ * I)) (uIcc x y) := by
    rcases h.1 with h | h
    · rw [uIcc_of_le h.lt.le]; exact h.inj
    · rw [uIcc_of_ge h.lt.le]; exact h.inj
  set A : Set ℂ := (fun θ : ℝ => q i (θ * I)) '' (uIcc x y ∩ {t | δ₀ ≤ |t - y|}) with hA
  have hAc : IsClosed A := ((isCompact_uIcc.inter_right (isClosed_le continuous_const (by
      fun_prop))).image (H.c_cont i)).isClosed
  have hvA : q i (y * I) ∉ A := by
    rintro ⟨t, ⟨ht, ht'⟩, he⟩
    have ht' : δ₀ ≤ |t - y| := ht'
    rw [hinj ht right_mem_uIcc he, sub_self, abs_zero] at ht'
    linarith
  obtain ⟨δ₁, h4, h5⟩ := H.box_avoid i y hAc hvA
  obtain ⟨j, a, b, t, hE, ht, ⟨x', hx', hxv⟩, hsub, z, hz, hzt, hzs⟩ := H.next₀ hs hyL (lt_min h1
      h4)
  have hx'ab : x' = a ∨ x' = b := by
    by_contra! hcon
    have h6 : x' ∈ Ioo a b := ⟨lt_of_le_of_ne hx'.1 hcon.1.symm, lt_of_le_of_ne hx'.2 hcon.2⟩
    have hyT : y ∈ T₁ q i := by rcases h.1 with h | h; exacts [h.hb, h.ha]
    obtain ⟨rfl, rfl⟩ := hE.param h6 (T₁_sub hyT) hxv
    exact hE.no _ h6 hyT
  have hcase : ∃ y', IsD V q j x' y' ∧ t ∈ uIcc x' y' := by
    rcases hx'ab with rfl | rfl
    · exact ⟨b, ⟨Or.inl hE, by rwa [uIcc_of_le hE.lt.le]⟩,
      by rw [uIcc_of_le hE.lt.le]; exact Ioo_subset_Icc_self ht⟩
    · exact ⟨a, ⟨Or.inr hE, by rwa [uIcc_of_ge hE.lt.le]⟩,
      by rw [uIcc_of_ge hE.lt.le]; exact Ioo_subset_Icc_self ht⟩
  obtain ⟨y', hD, hty⟩ := hcase
  refine ⟨j, x', y', hD, hxv, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rw [uIcc_comm] at hty
  have h6 : |t - x'| < δ₀ := by
    by_contra! hcon
    exact h5 z (Bx_mono (min_le_right _ _) hz) ⟨t, ⟨hty, hcon⟩, hzt.symm⟩
  have h7 := h3 (Bx_mono (min_le_left _ _) hz) (axis_mem.2 ⟨h1, h6⟩) hzt
  exact hzs ⟨by rw [h7]; simp, by rw [h7]; simpa using hside t hty⟩
omit H in
lemma IsD.vert {i : ι} {x y : ℝ} (h : IsD V q i x y) : x ∈ T₁ q i ∧ y ∈ T₁ q i := by
  rcases h.1 with h | h; exacts [⟨h.ha, h.hb⟩, ⟨h.hb, h.ha⟩]

omit H in
lemma IsD.ne {i : ι} {x y : ℝ} (h : IsD V q i x y) : q i (x * I) ≠ q i (y * I) := by
  rcases h.1 with h | h
  · exact fun e => h.lt.ne (h.inj (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) e)
  · exact fun e => h.lt.ne' (h.inj (right_mem_Icc.2 h.lt.le) (left_mem_Icc.2 h.lt.le) e)

/-- A closed walk without repetition in the outer boundary -/
structure Walk (V : Set ℂ) (q : ι → ℂ → ℂ) (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ) : Prop where
  N_pos : 0 < N
  d : ∀ k, IsD V q (i k) (x k) (y k)
  step : ∀ k, q (i (k + 1)) (x (k + 1) * I) = q (i k) (y k * I)
  turn : ∀ k, ¬ (i (k + 1) = i k ∧ x (k + 1) = y k ∧ y (k + 1) = x k)
  closed : q (i N) (x N * I) = q (i 0) (x 0 * I)
  inj : InjOn (fun k => q (i k) (x k * I)) (Iio N)

theorem exists_walk [Finite ι] [Nonempty ι] :
    ∃ (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ), Walk V q N i x y := by
  classical
  let D := { d : ι × ℝ × ℝ // IsD V q d.1 d.2.1 d.2.2 }
  have hstep :
    ∀ d : D,
      ∃ d' : D,
        q d'.val.1 (d'.val.2.1 * I) = q d.val.1 (d.val.2.2 * I) ∧
          ¬(d'.val.1 = d.val.1 ∧ d'.val.2.1 = d.val.2.2 ∧ d'.val.2.2 = d.val.2.1) :=
    fun d => by
    obtain ⟨j, x', y', h1, h2, h3⟩ := H.next d.property
    exact ⟨⟨(j, x', y'), h1⟩, h2, h3⟩
  choose f hf hf' using hstep
  obtain ⟨i₀, x₀, y₀, h₀⟩ := H.exists_d
  let d : ℕ → D := fun k => f^[k] ⟨(i₀, x₀, y₀), h₀⟩
  have hd : ∀ k, d (k + 1) = f (d k) := fun k => Function.iterate_succ_apply' _ _ _
  let v : ℕ → ℂ := fun k => q (d k).val.1 ((d k).val.2.1 * I)
  have hrep : ∃ n, ∃ m < n, v m = v n :=
    by
    obtain ⟨m, n, hmn, he⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := v) (t :=
        {v : ℂ | ∃ i, ∃ θ ∈ T₁ q i, v = q i (θ * I)}) (fun k => ⟨_, _, (d k).property.vert.1, rfl⟩)
        H.vert_fin
    exact ⟨n, m, hmn, he⟩
  obtain ⟨m, hm, he⟩ := Nat.find_spec hrep
  set n := Nat.find hrep with hn
  have hmin : ∀ k < n, ∀ l < k, v l ≠ v k := fun k hk l hl h =>
    Nat.find_min hrep hk ⟨l, hl, h⟩
  refine
    ⟨n - m, fun k => (d (m + k)).val.1, fun k => (d (m + k)).val.2.1, fun k =>
      (d (m + k)).val.2.2, by omega, fun k => (d (m + k)).property, fun k => ?_, fun k => ?_, ?_,
      fun k hk l hl hkl => ?_⟩
  · have := hf (d (m + k)); rw [← hd] at this; exact this
  · have := hf' (d (m + k)); rw [← hd] at this; exact this
  · have h1 : v (m + (n - m)) = v (m + 0) := by
      rw [show m + (n - m) = n by omega, add_zero]; exact he.symm
    exact h1
  · have hk : k < n - m := hk
    have hl : l < n - m := hl
    have hkl : v (m + k) = v (m + l) := hkl
    rcases lt_trichotomy k l with h | h | h
    · exact absurd hkl (hmin _ (by omega) _ (by omega))
    · exact h
    · exact absurd hkl.symm (hmin _ (by omega) _ (by omega))

end Sys

end PartWalk

section PartLoop

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} {N : ℕ} {i : ℕ → ι} {x y : ℕ → ℝ}

/-- the path of a walk, one unit of time for each edge -/
noncomputable def Γ (q : ι → ℂ → ℂ) (i : ℕ → ι) (x y : ℕ → ℝ) (u : ℝ) : ℂ :=
  q (i ⌊u⌋₊) ((x ⌊u⌋₊ + (u - ⌊u⌋₊) * (y ⌊u⌋₊ - x ⌊u⌋₊) : ℝ) * I)

namespace Walk
variable (W : Walk V q N i x y)
include W

lemma Γ_eq {k : ℕ} {u : ℝ} (h1 : (k : ℝ) ≤ u) (h2 : u ≤ k + 1) :
    Γ q i x y u = q (i k) ((x k + (u - k) * (y k - x k) : ℝ) * I) :=
  by
  rcases eq_or_lt_of_le h2 with h | h
  · have : ⌊u⌋₊ = k + 1 := by
      rw [h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring];
      exact Nat.floor_natCast _
    rw [Γ, this, h]
    have e1 :
      x (k + 1) + ((k : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * (y (k + 1) - x (k + 1)) = x (k + 1) :=
      by push_cast; ring
    have e2 : x k + ((k : ℝ) + 1 - k) * (y k - x k) = y k := by ring
    rw [e1, e2]; exact W.step k
  · have : ⌊u⌋₊ = k := (Nat.floor_eq_iff (k.cast_nonneg.trans h1)).2 ⟨h1, h⟩
    rw [Γ, this]

omit W in
lemma seg_mem {a b s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + s * (b - a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [hs.1, hs.2]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [hs.1, hs.2]

omit W in
/-- the edge of a directed edge, as an interval -/
lemma _root_.MLC.OuterB.Sys.IsD.edge {j : ι} {a b : ℝ} (h : IsD V q j a b) :
    ∃ a' b',
      IsE q j a' b' ∧
        uIcc a b = Icc a' b' ∧
          (∀ s ∈ Ioo (0 : ℝ) 1, a + s * (b - a) ∈ Ioo a' b') ∧
            ((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) :=
  by
  rcases h.1 with h | h
  · exact
      ⟨a, b, h, uIcc_of_le h.lt.le, fun s hs => by
        have := h.lt
        constructor <;> nlinarith [hs.1, hs.2], Or.inl ⟨rfl, rfl⟩⟩
  · exact
      ⟨b, a, h, uIcc_of_ge h.lt.le, fun s hs => by
        have := h.lt
        constructor <;> nlinarith [hs.1, hs.2], Or.inr ⟨rfl, rfl⟩⟩

/-- different steps of the walk use different edges -/
lemma distinct {k l : ℕ} (hkl : k < l) (hl : l < N) (h : i k = i l)
    (h' : (x k = x l ∧ y k = y l) ∨ (x k = y l ∧ y k = x l)) : False :=
  by
  rcases h' with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hkl.ne (W.inj (hkl.trans hl) hl (by simp only []; rw [h, h1]))
  · have h3 : q (i (k + 1)) (x (k + 1) * I) = q (i l) (x l * I) := by rw [W.step, h, h2]
    have h4 : k + 1 = l := W.inj (show k + 1 < N by omega) hl h3
    subst h4
    exact W.turn k ⟨h.symm, h2.symm, h1.symm⟩

lemma Γ_mem {u : ℝ} (hu : 0 ≤ u) : Γ q i x y u ∈ frontier (outer V) := by
  rw [W.Γ_eq (Nat.floor_le hu) (Nat.lt_floor_add_one u).le]
  exact (W.d _).2 _ (seg_mem ⟨by linarith [Nat.floor_le hu], by linarith [Nat.lt_floor_add_one u]⟩)

/-- an interior point of an edge is passed once -/
lemma Γ_once {k : ℕ} (hk : k < N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) N) (h : Γ q i x y (k + s) = Γ q i x y u) : u = k + s :=
  by
  obtain ⟨l, hl, hl1, hl2⟩ : ∃ l < N, (l : ℝ) ≤ u ∧ u ≤ l + 1 :=
    by
    rcases eq_or_lt_of_le hu.2 with h | h
    · have := W.N_pos
      refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [h, Nat.cast_sub (by omega)] <;> push_cast <;>
        linarith
    · exact ⟨⌊u⌋₊, (Nat.floor_lt hu.1).2 h, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
  rw [W.Γ_eq (k := k) (by linarith [hs.1]) (by linarith [hs.2]), W.Γ_eq hl1 hl2,
    add_sub_cancel_left] at h
  obtain ⟨a, b, hE, -, hE2, hE3⟩ := (W.d k).edge
  obtain ⟨a', b', hE', hE1', -, hE3'⟩ := (W.d l).edge
  have hm := seg_mem (a := x l) (b := y l) (s := u - l) ⟨by linarith, by linarith⟩
  rw [hE1'] at hm
  obtain ⟨e1, e2, e3, e4⟩ := hE.eq hE' (hE2 s hs) hm h
  have hkl : k = l :=
    by
    have h5 : (x k = x l ∧ y k = y l) ∨ (x k = y l ∧ y k = x l) :=
      by
      rcases hE3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE3' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    rcases lt_trichotomy k l with h6 | h6 | h6
    · exact (W.distinct h6 hl e1 h5).elim
    · exact h6
    · refine (W.distinct h6 hk e1.symm ?_).elim
      rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  subst hkl
  have hne : y k - x k ≠ 0 := fun h => (W.d k).ne (by rw [show y k = x k by linarith])
  have : u - k = s := mul_right_cancel₀ hne (by linarith)
  linarith

lemma Γ_inj : InjOn (Γ q i x y) (Ico 0 N) :=
  by
  intro u hu u' hu' h
  have hf := Nat.floor_le hu.1
  have hf' := Nat.floor_le hu'.1
  have hg := Nat.lt_floor_add_one u
  have hg' := Nat.lt_floor_add_one u'
  have hN : ⌊u⌋₊ < N := (Nat.floor_lt hu.1).2 hu.2
  have hN' : ⌊u'⌋₊ < N := (Nat.floor_lt hu'.1).2 hu'.2
  rcases eq_or_lt_of_le hf with h1 | h1
  · rcases eq_or_lt_of_le hf' with h2 | h2
    · have h3 : ∀ k : ℕ, Γ q i x y k = q (i k) (x k * I) := fun k => by
        rw [W.Γ_eq (k := k) le_rfl (by linarith)]; simp
      rw [← h1, ← h2, h3, h3] at h
      rw [← h1, ← h2, W.inj hN hN' h]
    · have :=
        W.Γ_once hN' (s := u' - ⌊u'⌋₊) ⟨by linarith, by linarith⟩ (Ico_subset_Icc_self hu)
          (by rw [add_sub_cancel]; exact h.symm)
      linarith
  · have :=
      W.Γ_once hN (s := u - ⌊u⌋₊) ⟨by linarith, by linarith⟩ (Ico_subset_Icc_self hu')
        (by rw [add_sub_cancel]; exact h)
    linarith

/-- the loop -/
noncomputable def _root_.MLC.OuterB.Sys.Jw (q : ι → ℂ → ℂ) (N : ℕ) (i : ℕ → ι) (x y : ℕ → ℝ)
    (t : ℝ) : ℂ :=
  Γ q i x y (N * t)

lemma Np : (0 : ℝ) < N := by exact_mod_cast W.N_pos

lemma J_closed : Jw q N i x y 0 = Jw q N i x y 1 :=
  by
  have h3 : ∀ k : ℕ, Γ q i x y k = q (i k) (x k * I) := fun k => by
    rw [W.Γ_eq (k := k) le_rfl (by linarith)]; simp
  rw [Jw, Jw, mul_zero, mul_one, h3, W.closed, ← h3 0, Nat.cast_zero]

lemma J_inj : InjOn (Jw q N i x y) (Ico 0 1) := fun s hs t ht h =>
  by
  have hN := W.Np
  refine
    mul_left_cancel₀ hN.ne'
      (W.Γ_inj ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h)

omit W in
/-- the path on an edge -/
lemma J_piece (H : Sys q ε V) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I))
      (deriv (q (i k)) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) *
        ((N * (y k - x k) : ℝ) * I))
      t :=
  by
  have h1 : HasDerivAt (fun t : ℝ => x k + (N * t - k) * (y k - x k)) (N * (y k - x k)) t :=
    by
    have :=
      ((((hasDerivAt_id' t).const_mul (N : ℝ)).sub_const (k : ℝ)).mul_const
            (y k - x k)).const_add
        (x k)
    simpa using this
  exact (H.strict (i k) (H.ax _)).hasDerivAt.comp t (h1.ofReal_comp.mul_const I)

omit W in
lemma J_smooth (H : Sys q ε V) (k : ℕ) :
    ContDiff ℝ 1 (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I)) :=
  by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (J_piece (i := i) (x := x) (y := y) (N := N) H k t).differentiableAt, ?_⟩
  have :
    deriv (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I)) = fun t : ℝ =>
      deriv (q (i k)) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) *
        ((N * (y k - x k) : ℝ) * I) :=
    funext fun t => (J_piece (i := i) (x := x) (y := y) (N := N) H k t).deriv
  rw [this]
  refine Continuous.mul (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
  exact
    ContinuousAt.comp (f := fun t : ℝ => ((x k + (N * t - k) * (y k - x k) : ℝ) * I : ℂ))
      ((H.diff (i k)).analyticAt (isO.mem_nhds (H.ax _))).deriv.continuousAt (by fun_prop)

lemma J_eq {k : ℕ} {t : ℝ} (ht : t ∈ Icc (k / N : ℝ) ((k + 1) / N)) :
    Jw q N i x y t = q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) :=
  by
  have hN := W.Np
  exact
    W.Γ_eq (by have := (div_le_iff₀ hN).1 ht.1; linarith)
      (by have := (le_div_iff₀ hN).1 ht.2; linarith)

lemma J_pw (H : Sys q ε V) : PwSmooth (Jw q N i x y) :=
  by
  have hN := W.Np
  have hcont : ∀ k : ℕ, ContinuousOn (Jw q N i x y) (Icc 0 (k / N : ℝ)) := fun k => by
    induction k with
    | zero => simp
    | succ k
      ih =>
      have h1 :
        Icc (0 : ℝ) ((k + 1 : ℕ) / N) = Icc 0 (k / N : ℝ) ∪ Icc (k / N : ℝ) ((k + 1) / N) :=
        by rw [Icc_union_Icc_eq_Icc (by positivity) (by gcongr; linarith)]; push_cast; rfl
      rw [h1]
      exact
        ih.union_of_isClosed
          ((J_smooth (i := i) (x := x) (y := y) (N := N) H k).continuous.continuousOn.congr
            fun t ht => W.J_eq ht)
          isClosed_Icc isClosed_Icc
  refine
    ⟨by have := hcont N; rwa [div_self hN.ne'] at this,
      (Finset.range (N + 1)).image fun k : ℕ => ((k : ℝ) / N : ℝ), fun a b ha hab hb hd =>
      ?_⟩
  set k := ⌊(N : ℝ) * a⌋₊ with hk
  have h1 : (k : ℝ) ≤ N * a := Nat.floor_le (by positivity)
  have h2 : N * a < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := by
    have : (k : ℝ) < N := by nlinarith
    exact_mod_cast this
  have h3 : b ≤ (k + 1) / N := by
    by_contra! hcon
    have g1 : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Ioo a b :=
      ⟨by rw [lt_div_iff₀ hN]; push_cast; linarith, by push_cast; exact hcon⟩
    exact
      disjoint_left.1 hd g1
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega), rfl⟩))
  have hsub : Icc a b ⊆ Icc (k / N : ℝ) ((k + 1) / N) :=
    Icc_subset_Icc (by rw [div_le_iff₀ hN]; linarith) h3
  have heq :
    EqOn (Jw q N i x y) (fun t : ℝ => q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I))
      (Icc a b) :=
    fun t ht => W.J_eq (hsub ht)
  refine
    ⟨(J_smooth (i := i) (x := x) (y := y) (N := N) H k).contDiffOn.congr heq, fun t ht =>
      ?_⟩
  rw [derivWithin_congr heq (heq ht),
    (J_piece (i := i) (x := x) (y := y) (N := N) H k t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab t ht)]
  have hne : y k - x k ≠ 0 := fun h => (W.d k).ne (by rw [show y k = x k by linarith])
  refine mul_ne_zero (H.dne _ _ (H.ax _)) (mul_ne_zero ?_ I_ne_zero)
  exact_mod_cast mul_ne_zero hN.ne' hne

end Walk
end Sys

/-- disjoint pieces of the parameter circles -/
lemma sum_vol {κ ι : Type*} [Fintype κ] [Fintype ι] (i : κ → ι) (S : κ → Set ℝ)
    (hm : ∀ k, MeasurableSet (S k)) (hs : ∀ k, S k ⊆ Icc 0 (2 * π))
    (hd : ∀ k l, k ≠ l → i k = i l → Disjoint (S k) (S l)) :
    ∑ k, volume (S k) ≤ Fintype.card ι * ENNReal.ofReal (2 * π) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ i]
  calc
    _ ≤ ∑ _j : ι, ENNReal.ofReal (2 * π) :=
      by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : (Finset.univ.filter fun k => i k = j : Set κ).PairwiseDisjoint S :=
        fun k hk l hl hkl =>
        hd k l hkl
          (by
            rw [(Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2,
              (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2])
      rw [← measure_biUnion_finset h1 fun k _ => hm k]
      refine (measure_mono (μ := volume) (iUnion₂_subset fun k _ => hs k)).trans ?_
      rw [Real.volume_Icc, sub_zero]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

namespace Sys
variable {ι : Type*} {q : ι → ℂ → ℂ} {ε : ℝ} {V : Set ℂ} {N : ℕ} {i : ℕ → ι} {x y : ℕ → ℝ}
namespace Walk
variable (W : Walk V q N i x y)
include W

lemma J_front {t : ℝ} (ht : 0 ≤ t) : Jw q N i x y t ∈ frontier (outer V) :=
  W.Γ_mem (mul_nonneg W.Np.le ht)

lemma wind_out (H : Sys q ε V) {z : ℂ} (hz : z ∈ outer V) : wind (Jw q N i x y) z = 0 := by
  have hJc := (W.J_pw H).1
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hJc).isBounded.exists_norm_le
  obtain ⟨-, h2, h3, -⟩ := outer_spec H.bdd
  obtain ⟨z', hz', hR'⟩ : ∃ z' ∈ outer V, R < ‖z'‖ := by
    by_contra! h; exact h3 (isBounded_iff_forall_norm_le.2 ⟨R, h⟩)
  rw [wind_const hJc W.J_closed h2.2 (fun p hp t ht h => H.L_not (W.J_front ht.1) (h ▸ hp)) hz hz']
  exact wind_far hJc W.J_closed (fun t ht => hR _ ⟨t, ht, rfl⟩) hR'

lemma wind_in [Finite ι] (H : Sys q ε V) {z : ℂ} (hz : z ∈ V) :
    wind (Jw q N i x y) z = 1 ∨ wind (Jw q N i x y) z = -1 :=
  by
  have hJc := (W.J_pw H).1
  have hN := W.Np
  have hVc : ∀ z' ∈ V, wind (Jw q N i x y) z = wind (Jw q N i x y) z' := fun z' hz' =>
    wind_const hJc W.J_closed H.conn
      (fun p hp t ht h => H.V_not hp (h ▸ frontier_subset_closure (W.J_front ht.1))) hz hz'
  obtain ⟨a, b, hE, -, hE2, -⟩ := (W.d 0).edge
  have hκ : y 0 - x 0 ≠ 0 := fun h => (W.d 0).ne (by rw [show y 0 = x 0 by linarith])
  set κ := y 0 - x 0 with hκd
  set θ := x 0 + 1 / 2 * κ with hθ
  have hθE : θ ∈ Ioo a b := hE2 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 2 : ℝ) ≤ N :=
    by
    have : (1 : ℝ) ≤ N := by exact_mod_cast W.N_pos
    linarith
  have hΓθ : Γ q i x y ((0 : ℕ) + 1 / 2) = q (i 0) (θ * I) := by
    rw [W.Γ_eq (k := 0) (by norm_num) (by norm_num)]; congr 3; push_cast; ring
  have hθL : q (i 0) (θ * I) ∈ frontier (outer V) := by rw [← hΓθ]; exact W.Γ_mem (by norm_num)
  obtain ⟨δ, h3, h4, h5, h6⟩ := H.iso hE hθE
  have hso :=
    H.side_out h3 h4
      (fun z hz hz' => by obtain ⟨j, θ', -, h7⟩ := H.L_K hz'; exact h6 z hz j θ' h7) hθL
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |κ| = κ :=
    by
    rcases lt_or_gt_of_ne hκ with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hκ0 : 0 < |κ| := abs_pos.2 hκ
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : (σ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hσn]; norm_num)
  set δ₁ := min (δ / 2) (|κ| / 4) with hδ₁
  have hδ0 : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδl : δ₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδκ : δ₁ / |κ| ≤ 1 / 4 := by
    rw [div_le_iff₀ hκ0]
    linarith [min_le_right (δ / 2) (|κ| / 4)]
  have hδκ0 : 0 < δ₁ / |κ| := by positivity
  set φ : ℂ → ℂ := fun ζ => θ * I + σ * ζ with hφ
  have hφB : MapsTo φ (ball 0 δ) (Bx θ δ) := fun ζ hζ =>
    by
    have h7 : ‖(σ : ℂ) * ζ‖ < δ := by
      rw [norm_mul, hσn, one_mul]
      exact mem_ball_zero_iff.1 hζ
    constructor
    · refine lt_of_le_of_lt (le_of_eq ?_) ((abs_re_le_norm _).trans_lt h7)
      congr 1
      simp [hφ]
    · refine lt_of_le_of_lt (le_of_eq ?_) ((abs_im_le_norm _).trans_lt h7)
      congr 1
      simp [hφ]
  have hj :=
    jump (J := Jw q N i x y) hJc W.J_closed (Q := fun ζ => q (i 0) (φ ζ)) (δ := δ₁) (δ' :=
      δ) hδ0 hδl ((H.diff (i 0)).comp (by fun_prop) fun ζ hζ => Bx_re h4 (hφB hζ))
      (fun ζ hζ ζ' hζ' h => by have := h5 (hφB hζ) (hφB hζ') h; simpa [hφ, hσ0] using this)
      (t₁ := (1 / 2 - δ₁ / |κ|) / N) (t₂ := (1 / 2 + δ₁ / |κ|) / N)
      (div_nonneg (by linarith) hN.le) (by gcongr; linarith)
      (by
        rw [div_le_one hN]; have : (1 : ℝ) ≤ N := by exact_mod_cast W.N_pos
        linarith)
      (y := fun t => |κ| * (N * t - 1 / 2)) (by fun_prop) (by field_simp; ring)
      (by field_simp; ring)
      (fun t ht => by
        have a1 := (div_le_iff₀ hN).1 ht.1
        have a2 := (le_div_iff₀ hN).1 ht.2
        have a3 : δ₁ = |κ| * (δ₁ / |κ|) := by field_simp
        rw [abs_mul, abs_abs, a3]
        exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) hκ0.le)
      (fun t ht => by
        have a1 := (div_le_iff₀ hN).1 ht.1
        have a2 := (le_div_iff₀ hN).1 ht.2
        rw [W.J_eq (k := 0)
            ⟨by rw [Nat.cast_zero, zero_div]; by_contra! h; nlinarith, by
              rw [le_div_iff₀ hN]; push_cast; linarith⟩]
        simp only [hφ]
        congr 1
        have a3 : x 0 + (N * t - ((0 : ℕ) : ℝ)) * κ = θ + σ * (|κ| * (N * t - 1 / 2)) := by
          rw [← mul_assoc, hσκ, hθ]; push_cast; ring
        rw [a3]; push_cast; ring)
      (fun t ht hto h =>
        hto
          (by
            have h7 :=
              W.Γ_once (k := 0) W.N_pos (s := 1 / 2) ⟨by norm_num, by norm_num⟩ (u := N * t)
                ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
                (by rw [hΓθ]; simpa [hφ, Jw] using h.symm)
            push_cast at h7
            constructor
            · rw [div_lt_iff₀ hN]; linarith
            · rw [lt_div_iff₀ hN]; linarith))
  obtain ⟨η, ⟨-, h7⟩, h8, h9⟩ := (hj.and (Ioo_mem_nhdsGT h3)).exists
  have hη :
    ∀ s : ℝ,
      |s| = 1 → φ ((s * η : ℝ) : ℂ) ∈ Bx θ δ ∧ (φ ((s * η : ℝ) : ℂ)).re = σ * (s * η) :=
    fun s hs =>
    ⟨hφB
        (by
          rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul,
            abs_of_pos h8];
          exact h9),
      by simp [hφ]⟩
  obtain ⟨p1, p2⟩ := hη 1 (by simp)
  obtain ⟨m1, m2⟩ := hη (-1) (by simp)
  rw [one_mul] at p1 p2
  rw [neg_one_mul, ofReal_neg] at m1 m2
  rcases hσ with rfl | rfl
  · have e1 := W.wind_out H (hso _ p1 (by rw [p2]; linarith))
    rw [hVc _ (H.inn (i 0) _ (by rw [m2]; linarith : (φ (-(η : ℂ))).re < 0))]
    left; rw [← h7, e1, sub_zero]
  · have e1 := W.wind_out H (hso _ m1 (by rw [m2]; linarith))
    rw [hVc _ (H.inn (i 0) _ (by rw [p2]; linarith : (φ (η : ℂ)).re < 0))]
    right; rw [← h7, e1]; ring

lemma length [Fintype ι] (H : Sys q ε V) {X : Set ℂ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlam : ∀ j, ∀ θ : ℝ, lam X (q j (θ * I)) * ‖deriv (q j) (θ * I)‖ = ℓ) :
    len X (Jw q N i x y) ≤ ENNReal.ofReal (Fintype.card ι * (2 * π * ℓ)) := by
  classical
  have hN := W.Np
  have hπ := Real.pi_pos
  choose a b hE hE1 hE2 hE3 using fun k => (W.d k).edge
  have hab : ∀ k, |y k - x k| = b k - a k := fun k =>
    by
    have := (hE k).lt
    rcases hE3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, abs_of_pos (by linarith)]
    · rw [h1, h2, abs_of_neg (by linarith)]; ring
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ k : Fin N, Icc ((k : ℕ) / N : ℝ) (((k : ℕ) + 1) / N) :=
    fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · have hN1 : 0 < N := W.N_pos
      refine mem_iUnion.2 ⟨⟨N - 1, by omega⟩, ?_⟩
      have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [this]
      constructor
      · rw [div_le_iff₀ hN]; rw [h]; linarith
      · rw [le_div_iff₀ hN]; rw [h]; linarith
    · have h1 : 0 ≤ N * t := mul_nonneg hN.le ht.1
      refine mem_iUnion.2 ⟨⟨⌊N * t⌋₊, (Nat.floor_lt h1).2 (by nlinarith)⟩, ?_⟩
      constructor
      · rw [div_le_iff₀ hN]; simp only []; linarith [Nat.floor_le h1]
      · rw [le_div_iff₀ hN]; simp only []; linarith [Nat.lt_floor_add_one (N * t)]
  have hpiece :
    ∀ k : ℕ,
      ∫⁻ t in Icc (k / N : ℝ) ((k + 1) / N),
          ENNReal.ofReal (lam X (Jw q N i x y t) * ‖deriv (Jw q N i x y) t‖) =
        ENNReal.ofReal ℓ * volume (Ioo (a k) (b k)) :=
    fun k =>
    by
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
      setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (ℓ * (N * |y k - x k|)))
        measurableSet_Ioo fun t ht => ?_,
      setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo, hab, ←
      ENNReal.ofReal_mul (by have := (hE k).lt; positivity), ← ENNReal.ofReal_mul hℓ]
    · congr 1; field_simp; ring
    · have h1 :
        Jw q N i x y =ᶠ[𝓝 t] fun t : ℝ =>
          q (i k) ((x k + (N * t - k) * (y k - x k) : ℝ) * I) :=
        by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht using
          W.J_eq (Ioo_subset_Icc_self ht)
      simp only []
      rw [h1.deriv_eq, (J_piece (i := i) (x := x) (y := y) (N := N) H k t).deriv,
        W.J_eq (Ioo_subset_Icc_self ht), norm_mul, ← mul_assoc, hlam]
      congr 2
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN]
  have hdis :
    ∀ k < N, ∀ l < N, k ≠ l → i k = i l → Disjoint (Ioo (a k) (b k)) (Ioo (a l) (b l)) :=
    fun k hk l hl hkl hi =>
    by
    have key :
      ∀ k l, k < l → l < N → i k = i l → Disjoint (Ioo (a k) (b k)) (Ioo (a l) (b l)) :=
      fun k l hkl hl hi => by
      rw [disjoint_left]
      intro θ h1 h2
      obtain ⟨-, e1, e2, -⟩ := (hE k).eq (hE l) h1 (Ioo_subset_Icc_self h2) (by rw [hi])
      refine W.distinct hkl hl hi ?_
      rcases hE3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hE3 l with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key k l h hl hi
    · exact (key l k h hk hi.symm).symm
  have hsum :
    ∑ k : Fin N, volume (Ioo (a k) (b k)) ≤ Fintype.card ι * ENNReal.ofReal (2 * π) := by
    exact
      sum_vol (fun k : Fin N => i k) (fun k => Ioo (a k) (b k)) (fun _ => measurableSet_Ioo)
        (fun k => Ioo_subset_Icc_self.trans (hE k).sub) fun k l hkl hi =>
        hdis k k.isLt l l.isLt (fun h => hkl (Fin.ext h)) hi
  calc
    len X (Jw q N i x y) ≤ ∑ k : Fin N, ENNReal.ofReal ℓ * volume (Ioo (a k) (b k)) :=
      by
      rw [len]
      refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun k _ => (hpiece k).le
    _ ≤ ENNReal.ofReal ℓ * (Fintype.card ι * ENNReal.ofReal (2 * π)) := by
      rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ←
        ENNReal.ofReal_mul hℓ];
      congr 1; ring

end Walk

/-- **The outer boundary.** -/
theorem exists_loop [Fintype ι] [Nonempty ι] (H : Sys q ε V) :
    ∃ J : ℝ → ℂ,
      PwSmooth J ∧
        J 0 = J 1 ∧
          InjOn J (Ico 0 1) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ frontier (outer V)) ∧
              (∀ z ∈ V, wind J z = 1 ∨ wind J z = -1) ∧
                ∀ (X : Set ℂ) (ℓ : ℝ),
                  0 ≤ ℓ →
                    (∀ j, ∀ θ : ℝ, lam X (q j (θ * I)) * ‖deriv (q j) (θ * I)‖ = ℓ) →
                      len X J ≤ ENNReal.ofReal (Fintype.card ι * (2 * π * ℓ)) :=
  by
  obtain ⟨N, i, x, y, W⟩ := H.exists_walk
  exact
    ⟨_, W.J_pw H, W.J_closed, W.J_inj, fun t ht => W.J_front ht.1, fun z hz =>
      W.wind_in H hz, fun X ℓ h1 h2 => W.length H h1 h2⟩

end Sys

end PartLoop

section PartBalls

/-! ## 3. Hyperbolic balls -/

/-- the Euclidean radius of the hyperbolic disk of radius `R` about `0` -/
noncomputable def rr (R : ℝ) : ℝ := (Real.exp R - 1) / (Real.exp R + 1)

lemma rr_pos {R : ℝ} (hR : 0 < R) : 0 < rr R :=
  div_pos (by linarith [Real.one_lt_exp_iff.2 hR]) (by positivity)
lemma rr_lt (R : ℝ) : rr R < 1 := by rw [rr, div_lt_one (by positivity)]; linarith

lemma dd_lt_iff {w : ℂ} (hw : ‖w‖ < 1) (R : ℝ) : dd 0 w < R ↔ ‖w‖ < rr R :=
  by
  have := Real.exp_pos R
  rw [rr, ← Real.exp_lt_exp, exp_dd_zero hw, Pick.E, div_lt_iff₀ (by linarith),
    lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

lemma dd_eq_iff {w : ℂ} (hw : ‖w‖ < 1) (R : ℝ) : dd 0 w = R ↔ ‖w‖ = rr R :=
  by
  have := Real.exp_pos R
  rw [rr, ← Real.exp_injective.eq_iff, exp_dd_zero hw, Pick.E, div_eq_iff (by linarith),
    eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

lemma sinh_rr (R : ℝ) : 2 * rr R / (1 - rr R ^ 2) = Real.sinh R := by
  have h1 := Real.exp_pos R
  have h2 : 1 - rr R ^ 2 ≠ 0 := by
    have h3 := rr_lt R
    have h4 : -1 < rr R := by rw [rr, lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  rw [Real.sinh_eq, Real.exp_neg, div_eq_iff h2, rr]
  field_simp
  ring

/-- the ball about `P a` as the image of a disk about `0` -/
lemma Bl_zero {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) (R : ℝ) :
    Bl P (P a) R = (fun w => P (mob a w)) '' ball 0 (rr R) :=
  by
  rw [Bl_eq hP ha]
  ext z; constructor
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    have h3 := mob_neg_lt ha h1
    rw [dd_mob] at h2
    exact ⟨mob (-a) b, mem_ball_zero_iff.2 ((dd_lt_iff h3 R).1 h2), by
      change P (mob a (mob (-a) b)) = P b
      rw [mob_neg_mob ha h1]⟩
  · rintro ⟨w, hw, rfl⟩
    have h1 := mem_ball_zero_iff.1 hw
    have h2 := h1.trans (rr_lt R)
    refine ⟨mob a w, ⟨norm_mob_lt ha h2, ?_⟩, rfl⟩
    have h3 := dd_mob_mob ha (x := 0) (y := w) (by simp) h2
    rw [mob_zero] at h3; rw [h3]; exact (dd_lt_iff h2 R).2 h1

/--
two hyperbolic circles of the same radius with different centers have finitely many common points
-/
lemma circles_fin {b : ℂ} (hb : ‖b‖ < 1) (hb0 : b ≠ 0) {r : ℝ} (hr1 : r < 1) :
    {w : ℂ | ‖w‖ = r ∧ dd b w = dd 0 w}.Finite :=
  by
  set t₀ : ℝ := ‖b‖ ^ 2 * (1 + r ^ 2) / 2 with ht₀
  set s₀ : ℝ := √((‖b‖ * r) ^ 2 - t₀ ^ 2) with hs₀
  refine
    (show ({(⟨t₀, s₀⟩ : ℂ) / conj b, (⟨t₀, -s₀⟩ : ℂ) / conj b} : Set ℂ).Finite by
          simp).subset
      ?_
  rintro w ⟨hw, hd⟩
  have hw1 : ‖w‖ < 1 := by rw [hw]; exact hr1
  have hcb : conj b ≠ 0 := (map_ne_zero _).2 hb0
  have h1 : pd b w = r :=
    by
    have h2 := pd_le_of_dd hb hw1 (by simp) hw1 hd.le
    have h3 := pd_le_of_dd (by simp) hw1 hb hw1 hd.ge
    rw [pd_zero, hw] at h2 h3; exact le_antisymm h2 h3
  have hden : 0 < ‖1 - conj b * w‖ := norm_pos_iff.2 (Pick.den_ne hb hw1)
  have hr0 : 0 ≤ r := hw ▸ norm_nonneg w
  have h2 : ‖b - w‖ ^ 2 = r ^ 2 * ‖1 - conj b * w‖ ^ 2 := by
    rw [pd, div_eq_iff hden.ne'] at h1; rw [h1]; ring
  set z := conj b * w with hz
  have hzn : ‖z‖ ^ 2 = (‖b‖ * r) ^ 2 := by rw [hz, norm_mul, RCLike.norm_conj, hw]
  have h3 : z.re = t₀ :=
    by
    have e1 : ‖b - w‖ ^ 2 = ‖b‖ ^ 2 + ‖w‖ ^ 2 - 2 * z.re := by
      simp only [Complex.sq_norm, normSq_apply, hz]; simp; ring
    have e2 : ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
      simp only [Complex.sq_norm, normSq_apply]; simp; ring
    rw [e1, e2, hzn, hw] at h2
    have h4 : 1 - r ^ 2 ≠ 0 := by nlinarith
    refine mul_right_cancel₀ h4 ?_
    rw [ht₀]; nlinarith
  have h4 : z.im ^ 2 = (‖b‖ * r) ^ 2 - t₀ ^ 2 := by
    rw [← hzn, ← h3, Complex.sq_norm, normSq_apply]; ring
  have h5 : w = z / conj b := by rw [hz, mul_div_cancel_left₀ _ hcb]
  rcases
    sq_eq_sq_iff_eq_or_eq_neg.1
      (show z.im ^ 2 = s₀ ^ 2 by rw [hs₀, Real.sq_sqrt (by rw [← h4]; positivity), h4]) with
    h6 | h6
  · left; rw [h5]; congr 1; exact Complex.ext h3 h6
  · right; rw [h5]; congr 1; exact Complex.ext h3 h6

/-- the point of the circle of radius `r` -/
lemma circ_eq {r : ℝ} (hr : 0 < r) {θ θ' : ℝ}
    (h : (r : ℂ) * exp (θ * I) = r * exp (θ' * I)) : ∃ n : ℤ, θ' = θ + n * (2 * π) :=
  by
  obtain ⟨n, hn⟩ :=
    exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (by exact_mod_cast hr.ne') h).symm
  refine ⟨n, ?_⟩
  have h1 : ((θ' : ℝ) : ℂ) * I = ((θ + n * (2 * π) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ I_ne_zero h1

lemma circ_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

lemma circ_fin {r : ℝ} (hr : 0 < r) {F : Set ℂ} (hF : F.Finite) :
    {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) ∈ F}.Finite :=
  by
  have h1 :
    {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) ∈ F} =
      ⋃ w ∈ F, {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) = w} :=
    by ext θ; simp
  rw [h1]
  refine hF.biUnion fun w _ => ?_
  rcases
    Set.eq_empty_or_nonempty {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) = w} with
    h | ⟨θ₀, h2, h3⟩
  · rw [h]; exact finite_empty
  · refine (show ({θ₀ - 2 * π, θ₀, θ₀ + 2 * π} : Set ℝ).Finite by simp).subset ?_
    rintro θ ⟨h4, h5⟩
    obtain ⟨n, hn⟩ := circ_eq hr (h3.trans h5.symm)
    have hp := Real.two_pi_pos
    have a1 : (-2 : ℝ) < n := by by_contra! hc; nlinarith [h2.1, h2.2, h4.1, h4.2]
    have a2 : (n : ℝ) < 2 := by by_contra! hc; nlinarith [h2.1, h2.2, h4.1, h4.2]
    have b1 : -2 < n := by exact_mod_cast a1
    have b2 : n < 2 := by exact_mod_cast a2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · left; rw [hn]; push_cast; ring
    · right; left; rw [hn]; push_cast; ring
    · right; right; rw [mem_singleton_iff, hn]; push_cast; ring

/--
the coincidences of two projected circles, or of one with itself, are locally finite in number
-/
lemma coinc_local {Y : Set ℂ} {P Q : ℂ → ℂ} (hP : Univ Y P) (hQ : Univ Y Q)
    (hPQ : P 0 = Q 0 → P = Q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (x : ℝ × ℝ) :
    ∃ W ∈ 𝓝 x,
      (W ∩
          {y |
            (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧
              P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
                ¬(P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))}).Finite :=
  by
  have hlt : ∀ θ : ℝ, ‖(r : ℂ) * exp (θ * I)‖ < 1 := fun θ => by
    rw [circ_norm hr]
    exact hr1
  have hcc : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  have hP' : Continuous fun θ : ℝ => P (r * exp (θ * I)) :=
    hP.diff.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
  have hQ' : Continuous fun θ : ℝ => Q (r * exp (θ * I)) :=
    hQ.diff.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
  by_cases he : P (r * exp (x.1 * I)) = Q (r * exp (x.2 * I))
  · obtain ⟨T, k1, k2, k3, k4, k5⟩ := transfer hP hQ (hlt x.1) (hlt x.2) he.symm
    obtain ⟨U, hUo, hU, -, hUi⟩ := hQ.local_inj (mem_ball1.2 (hlt x.2))
    have hTc : Continuous fun θ : ℝ => T (r * exp (θ * I)) :=
      k1.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
    have hW : {y : ℝ × ℝ | T (r * exp (y.1 * I)) ∈ U ∧ (r : ℂ) * exp (y.2 * I) ∈ U} ∈ 𝓝 x :=
      ((hUo.preimage (hTc.comp continuous_fst)).inter
            (hUo.preimage (hcc.comp continuous_snd))).mem_nhds
        ⟨by change T _ ∈ U; rw [k4]; exact hU, hU⟩
    have hT0 : ‖T 0‖ < 1 := mem_ball1.1 (k2 (by simp))
    have hTi : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → T a = T b → a = b := fun a b ha hb h =>
      dd_eq_zero ha hb (by rw [← k5 a b ha hb, h, dd_self])
    refine ⟨_, hW, ?_⟩
    have key :
      ∀ y : ℝ × ℝ,
        (T (r * exp (y.1 * I)) ∈ U ∧ (r : ℂ) * exp (y.2 * I) ∈ U) →
          P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) →
            T (r * exp (y.1 * I)) = r * exp (y.2 * I) :=
      fun y hy h => hUi hy.1 hy.2 (by rw [k3 _ (hlt _), h])
    by_cases hb : T 0 = 0
    · have hPQ' := hPQ (by rw [← k3 0 (by simp), hb])
      have hid : EqOn T id (ball 0 1) :=
        hP.lift_unique k1 differentiableOn_id k2
          (fun z hz => by have := k3 z (mem_ball1.1 hz); rw [← hPQ'] at this; exact this)
          (a := 0) (by simp) hb
      convert finite_empty
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨h1, -, h3, h4⟩
      have h5 := key y h1 h3
      rw [hid (mem_ball1.2 (hlt _))] at h5
      exact h4 ⟨hPQ', circ_eq hr h5⟩
    · have hF := circles_fin hT0 hb hr1
      have hF' : {a : ℂ | ‖a‖ < 1 ∧ T a ∈ {w : ℂ | ‖w‖ = r ∧ dd (T 0) w = dd 0 w}}.Finite :=
        Set.Finite.of_finite_image (f := T)
          (hF.subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)) fun a ha b hb h =>
          hTi a b ha.1 hb.1 h
      refine ((circ_fin hr hF').prod (circ_fin hr hF)).subset ?_
      rintro y ⟨h1, ⟨h2, h2'⟩, h3, -⟩
      have h5 := key y h1 h3
      have h6 : (r : ℂ) * exp (y.2 * I) ∈ {w : ℂ | ‖w‖ = r ∧ dd (T 0) w = dd 0 w} :=
        by
        refine ⟨circ_norm hr _, ?_⟩
        rw [← h5, k5 _ _ (by simp) (hlt _), h5, dd, dd, pd_zero, pd_zero, circ_norm hr,
          circ_norm hr]
      exact ⟨⟨h2, hlt _, by rw [h5]; exact h6⟩, h2', h6⟩
  · refine
      ⟨{y | P (r * exp (y.1 * I)) ≠ Q (r * exp (y.2 * I))},
        (isOpen_ne_fun (hP'.comp continuous_fst) (hQ'.comp continuous_snd)).mem_nhds he, ?_⟩
    convert finite_empty
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨h1, -, h2, -⟩
    exact h1 h2

/-- the coincidences are finite in number -/
lemma coinc_fin {Y : Set ℂ} {P Q : ℂ → ℂ} (hP : Univ Y P) (hQ : Univ Y Q)
    (hPQ : P 0 = Q 0 → P = Q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    {y : ℝ × ℝ |
        (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧
          P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
            ¬(P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))}.Finite :=
  by
  set Z :=
    {y : ℝ × ℝ |
      (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧
        P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
          ¬(P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))} with
    hZ
  have h1 : (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) ∩ Z).Finite :=
    by
    refine
      (isCompact_Icc.prod isCompact_Icc).induction_on (p := fun s : Set (ℝ × ℝ) =>
        (s ∩ Z).Finite) (by simp)
        (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
        (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) fun x _ =>
        ?_
    obtain ⟨W, hW, h⟩ := coinc_local hP hQ hPQ hr hr1 x
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩
  exact h1.subset fun y hy => ⟨hy.1, hy⟩

lemma open_image {f : ℂ → ℂ} {O S : Set ℂ} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O)
    (hd : ∀ z ∈ O, deriv f z ≠ 0) (hS : IsOpen S) (hSO : S ⊆ O) : IsOpen (f '' S) :=
  by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [←
    ((hf.analyticAt (hO.mem_nhds (hSO hz))).hasStrictDerivAt).map_nhds_eq (hd z (hSO hz))]
  exact image_mem_map (hS.mem_nhds hz)

/--
**The balls form a system of curves.** `p` is the covering `P p` with `P p 0 = p`; the circles are
the images of the circle of radius `rr R`.
-/
theorem ballSys {ι : Type*} [Finite ι] {Y : Set ℂ} {P : ι → ℂ → ℂ} (hP : ∀ i, Univ Y (P i))
    (hinj : ∀ i j, P i 0 = P j 0 → i = j) {R : ℝ} (hR : 0 < R)
    (hc : IsConnected (⋃ i, P i '' ball 0 (rr R))) :
    Sys (fun i ζ => P i (rr R * exp ζ)) (-Real.log (rr R)) (⋃ i, P i '' ball 0 (rr R)) :=
  by
  have hr := rr_pos hR
  have hr1 := rr_lt R
  have hn : ∀ ζ : ℂ, ‖(rr R : ℂ) * exp ζ‖ = rr R * Real.exp ζ.re := fun ζ => by
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hr.le]
  have hlt : ∀ ζ : ℂ, ζ.re < -Real.log (rr R) → ‖(rr R : ℂ) * exp ζ‖ < 1 := fun ζ hζ => by
    rw [hn, ← lt_div_iff₀' hr, one_div, ← Real.lt_log_iff_exp_lt (inv_pos.2 hr),
      Real.log_inv];
    exact hζ
  have hder :
    ∀ i ζ,
      ζ.re < -Real.log (rr R) →
        HasDerivAt (fun ζ => P i (rr R * exp ζ))
          (deriv (P i) (rr R * exp ζ) * (rr R * exp ζ)) ζ :=
    fun i ζ hζ =>
    by
    have h1 : HasDerivAt (P i) (deriv (P i) (rr R * exp ζ)) (rr R * exp ζ) :=
      ((hP i).diff.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball1.2 (hlt ζ hζ)))).hasDerivAt
    exact h1.comp ζ ((hasDerivAt_exp ζ).const_mul _)
  have hcb : closedBall (0 : ℂ) (rr R) ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hK : IsCompact (⋃ i, P i '' closedBall 0 (rr R)) :=
    isCompact_iUnion fun i =>
      (isCompact_closedBall _ _).image_of_continuousOn ((hP i).diff.continuousOn.mono hcb)
  have hVK : (⋃ i, P i '' ball 0 (rr R)) ⊆ ⋃ i, P i '' closedBall 0 (rr R) :=
    iUnion_mono fun i => image_mono ball_subset_closedBall
  have hop : IsOpen (⋃ i, P i '' ball 0 (rr R)) :=
    isOpen_iUnion fun i =>
      open_image isOpen_ball (hP i).diff (hP i).deriv_ne isOpen_ball
        (ball_subset_closedBall.trans hcb)
  refine
    ⟨neg_pos.2 (Real.log_neg hr hr1), fun i ζ hζ =>
      (hder i ζ hζ).differentiableAt.differentiableWithinAt, fun i ζ hζ => ?_, fun i ζ hζ =>
      ?_, hop, hc.2, hK.isBounded.subset hVK, fun z hz => ?_, fun i θ => ?_, fun i => ?_⟩
  · rw [(hder i ζ hζ).deriv]
    exact
      mul_ne_zero ((hP i).deriv_ne _ (mem_ball1.2 (hlt ζ hζ)))
        (mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _))
  · refine mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [hn]; exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.2 hζ)
  · rw [frontier, hop.interior_eq] at hz
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (closure_minimal hVK hK.isClosed hz.1)
    have h1 : ‖w‖ = rr R :=
      le_antisymm (mem_closedBall_zero_iff.1 hw)
        (by by_contra! h; exact hz.2 (mem_iUnion.2 ⟨i, w, mem_ball_zero_iff.2 h, rfl⟩))
    refine ⟨i, arg w, ?_⟩
    rw [← h1, norm_mul_exp_arg_mul_I]
  · rw [show ((θ + 2 * π : ℝ) * I : ℂ) = θ * I + 2 * π * I by push_cast; ring, exp_add,
      exp_two_pi_mul_I, mul_one]
  · have h1 : ∀ j, _ := fun j =>
      coinc_fin (hP i) (hP j) (fun h => by rw [hinj i j h]) hr hr1
    refine (finite_iUnion fun j => (h1 j).image Prod.fst).subset ?_
    rintro θ ⟨hθ, j, θ', he, hne⟩
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ' 0
    rw [zsmul_eq_mul, zero_add] at hn
    have hen : exp ((θ' + n * (2 * π) : ℝ) * I) = exp (θ' * I) := by
      rw [show ((θ' + n * (2 * π) : ℝ) * I : ℂ) = θ' * I + n * (2 * π * I) by push_cast; ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    refine
      mem_iUnion.2 ⟨j, (θ, θ' + n * (2 * π)), ⟨⟨hθ, Ico_subset_Icc_self hn⟩, ?_, ?_⟩, rfl⟩
    · rw [hen]; exact he
    · rintro ⟨h2, m, hm⟩
      refine hne ⟨hinj i j (by rw [h2]), m - n, ?_⟩
      push_cast; linarith

/--
**The outer boundary of a finite union of balls** (`ArmLoop.OuterBoundary`). It holds for every
radius: the generic choice of the radii in the paper is
not needed. -/
theorem outer_balls {E : Set ℂ} (hE : E.Finite) {P : ℂ → ℂ} (hP : Univ Eᶜ P) {N : Finset ℂ}
    (hN : (N : Set ℂ) ⊆ Eᶜ) {R : ℝ} (hR : 0 < R) (hc : IsConnected (⋃ p ∈ N, Bl P p R)) :
    ∃ J : ℝ → ℂ,
      PwSmooth J ∧
        J 0 = J 1 ∧
          InjOn J (Ico 0 1) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
                (∃ p ∈ N, ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ P a = p ∧ P b = J t ∧ dd a b = R) ∧
                  J t ∈ frontier (outer (⋃ p ∈ N, Bl P p R))) ∧
              (∀ z ∈ ⋃ p ∈ N, Bl P p R, wind J z = 1 ∨ wind J z = -1) ∧
                len Eᶜ J ≤ ENNReal.ofReal (N.card * (2 * π * Real.sinh R)) :=
  by
  have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hYc : IsPreconnected Eᶜ := (isPathConnected_compl hE).isConnected.isPreconnected
  have hr := rr_pos hR
  have hr1 := rr_lt R
  choose a ha haP using fun p : N => hP.surj hYo hYc p (hN p.property)
  have ha1 : ∀ p, ‖a p‖ < 1 := fun p => mem_ball1.1 (ha p)
  set Pp : N → ℂ → ℂ := fun p w => P (mob (a p) w) with hPp
  have hPU : ∀ p, Univ Eᶜ (Pp p) := fun p => univ_mob hP (ha1 p)
  have hP0 : ∀ p, Pp p 0 = p := fun p => by simp only [hPp]; rw [mob_zero, haP]
  have hV : (⋃ p ∈ N, Bl P p R) = ⋃ p : N, Pp p '' ball 0 (rr R) :=
    by
    rw [iUnion_subtype]
    refine iUnion₂_congr fun p hp => ?_
    have := Bl_zero hP (ha1 ⟨p, hp⟩) R
    rw [haP] at this; exact this
  rw [hV] at hc ⊢
  have H := ballSys hPU (fun i j h => Subtype.ext (by rw [← hP0 i, ← hP0 j, h])) hR hc
  have : Nonempty N := by
    obtain ⟨z, hz⟩ := hc.1
    exact ⟨(mem_iUnion.1 hz).choose⟩
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := H.exists_loop
  refine ⟨J, h1, h2, h3, fun t ht => ⟨?_, h4 t ht⟩, h5, ?_⟩
  · obtain ⟨p, θ, -, h7⟩ := H.L_K (h4 t ht)
    have h8 := circ_norm hr θ
    have h9 : ‖(rr R : ℂ) * exp (θ * I)‖ < 1 := by rw [h8]; exact hr1
    refine
      ⟨p, p.property, a p, mob (a p) (rr R * exp (θ * I)), ha1 p, norm_mob_lt (ha1 p) h9, haP p,
        h7.symm, ?_⟩
    have h10 := dd_mob_mob (ha1 p) (x := 0) (by simp) h9
    rw [mob_zero] at h10; rw [h10]; exact (dd_eq_iff h9 R).2 h8
  · have h7 :=
      h6 Eᶜ (Real.sinh R) (Real.sinh_nonneg_iff.2 hR.le) fun p θ =>
        by
        have h8 := circ_norm hr θ
        have h9 : ‖(rr R : ℂ) * exp (θ * I)‖ < 1 := by rw [h8]; exact hr1
        have h10 := (hPU p).lam_mul hYo (mem_ball1.2 h9)
        have h11 :
          HasDerivAt (fun ζ => Pp p (rr R * exp ζ))
            (deriv (Pp p) (rr R * exp (θ * I)) * (rr R * exp (θ * I))) (θ * I) :=
          by
          have h1 :
            HasDerivAt (Pp p) (deriv (Pp p) (rr R * exp (θ * I))) (rr R * exp (θ * I)) :=
            ((hPU p).diff.differentiableAt
                (isOpen_ball.mem_nhds (mem_ball1.2 h9))).hasDerivAt
          exact
            HasDerivAt.comp (h₂ := Pp p) (θ * I : ℂ) h1
              ((hasDerivAt_exp (θ * I)).const_mul (rr R : ℂ))
        rw [h11.deriv, norm_mul, ← mul_assoc, h10, h8, ← sinh_rr]; ring
    rwa [Fintype.card_coe] at h7

/-- **`OuterBoundary` is a theorem.** -/
theorem outerBoundary : OuterBoundary := fun E hE _ P hP N hN R hR hc =>
  by
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := outer_balls hE hP hN hR hc
  have hVo : IsOpen (⋃ p ∈ N, Bl P p R) :=
    by
    have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
    have hYc : IsPreconnected Eᶜ := (isPathConnected_compl hE).isConnected.isPreconnected
    refine isOpen_biUnion fun p hp => ?_
    obtain ⟨a, ha, rfl⟩ := hP.surj hYo hYc p (hN hp)
    rw [Bl_zero hP (mem_ball1.1 ha)]
    have hU := univ_mob hP (mem_ball1.1 ha)
    exact
      open_image isOpen_ball hU.diff hU.deriv_ne isOpen_ball (ball_subset_ball (rr_lt R).le)
  have hVb : ∀ t ∈ Icc (0 : ℝ) 1, J t ∉ ⋃ p ∈ N, Bl P p R := fun t ht h =>
    by
    have h7 := frontier_subset_closure (h4 t ht).2
    have h8 : Disjoint (⋃ p ∈ N, Bl P p R) (outer (⋃ p ∈ N, Bl P p R)) :=
      disjoint_left.2 fun z hz hz' => hz'.1 (subset_closure hz)
    exact disjoint_left.1 (h8.closure_right hVo) h h7
  refine
    ⟨fun _ => R, fun p _ => ⟨le_rfl, by linarith⟩, J, h1, h2, h3, fun t ht =>
      ⟨(h4 t ht).1, hVb t ht, frontier_subset_closure (h4 t ht).2⟩, h5,
      h6.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have := Real.sinh_le_sinh.2 (show R ≤ R + 1 by linarith)
  have := Real.pi_pos
  gcongr

end PartBalls

section PartCap

/-! ## 4. The rays -/

section Rays
variable {C p : ℝ} (G : Rays C p)

/-- the point of height `s` on the ray of angle `θ` -/
noncomputable def pt (s θ : ℝ) : ℂ := G.ψ (exp (s + 2 * π * θ * I))

lemma pt_zero (θ : ℝ) : pt G 0 θ = G.ψ (ex θ) := by rw [pt, Rays.exp_ray_zero]

lemma pt_congr {θ θ' : ℝ} (h : ex θ = ex θ') (s : ℝ) : pt G s θ = pt G s θ' := by
  rw [pt, pt, exp_ray, exp_ray, h]

lemma pt_ne_zero {s θ θ' : ℝ} (hs : 0 < s) : pt G s θ ≠ G.ψ (ex θ') :=
  G.ψ_ne_of_lt (by rw [Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 hs) (norm_ex _)

lemma pt_inj {s s' θ θ' : ℝ} (hs : 0 < s) (hs' : 0 ≤ s') (h : pt G s θ = pt G s' θ') :
    s = s' ∧ ex θ = ex θ' :=
  by
  have h1 : ex θ = ex θ' := by by_contra hne; exact Rays.ray_ne hs hs' hne h
  refine ⟨?_, h1⟩
  rcases eq_or_lt_of_le hs' with h0 | h0
  · rw [← h0, pt_zero] at h; exact absurd h (pt_ne_zero G hs)
  · have h2 :=
      G.ψ_inj (show 1 < ‖exp (s + 2 * π * θ * I : ℂ)‖ by
          rw [Rays.exp_ray_norm]
          exact Real.one_lt_exp_iff.2 hs)
        (show 1 < ‖exp (s' + 2 * π * θ' * I : ℂ)‖ by
          rw [Rays.exp_ray_norm]
          exact Real.one_lt_exp_iff.2 h0)
        h
    have h3 := congrArg norm h2
    rw [Rays.exp_ray_norm, Rays.exp_ray_norm] at h3
    exact Real.exp_injective h3

/-- angles in an interval of length less than `1` -/
lemma ex_inj {a θ θ' : ℝ} (h : θ ∈ Ico a (a + 1)) (h' : θ' ∈ Ico a (a + 1))
    (he : ex θ = ex θ') : θ = θ' :=
  by
  obtain ⟨m, hm⟩ := ex_eq.1 he
  have a1 : (-1 : ℝ) < m := by linarith [h.1, h.2, h'.1, h'.2]
  have a2 : (m : ℝ) < 1 := by linarith [h.1, h.2, h'.1, h'.2]
  have b1 : -1 < m := by exact_mod_cast a1
  have b2 : m < 1 := by exact_mod_cast a2
  obtain rfl : m = 0 := by omega
  simpa using hm

lemma pt_cont : ContinuousOn (fun x : ℝ × ℝ => pt G x.1 x.2) {x | 0 ≤ x.1} :=
  G.ψ_exp_cont.comp (f := fun x : ℝ × ℝ => (x.1 + 2 * π * x.2 * I : ℂ)) (by fun_prop)
    fun x hx => Rays.ray_Hr hx x.2

lemma exists_pt {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ∃ θ ∈ Ico a (a + 1), exp ((Real.log ‖z‖ : ℝ) + 2 * π * θ * I) = z :=
  by
  obtain ⟨t, ht⟩ :=
    exists_ex (z := z / ‖z‖)
      (by rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos t a
  refine ⟨_, hn, ?_⟩
  rw [exp_ray, Real.exp_log (norm_pos_iff.2 hz), zsmul_eq_mul, mul_one, ex_add, ex_int,
    mul_one, ht]
  exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hz)

/-- **`ψ` tends to infinity.** It is injective and conjugates squaring with `f`: a finite limit
`ℓ` at infinity is `0`, as `ψ` is odd, and then `c = 0`, so that
the cycle has period one. -/
lemma psi_infty (M : ℝ) : ∃ R : ℝ, 1 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → M ≤ ‖G.ψ z‖ := by
  have hOo : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  -- `ψ` omits a disk near infinity
  have h2 : ∀ᶠ y in 𝓝 (G.ψ 2), ∃ z ∈ ball (2 : ℂ) (1 / 2), G.ψ z = y := by
    have hsub : ball (2 : ℂ) (1 / 2) ⊆ {z : ℂ | 1 < ‖z‖} := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le (2 : ℂ) z
      rw [norm_sub_rev] at this; norm_num at this; rw [mem_ofPred_eq]; linarith
    have hd := G.ψ_diff.mono hsub
    have hi := G.ψ_inj.mono hsub
    have h3 : deriv G.ψ 2 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (by simp)
    have h4 := ((hd.analyticAt (isOpen_ball.mem_nhds (by simp : (2 : ℂ) ∈ ball (2 : ℂ)
        (1 / 2)))).hasStrictDerivAt).map_nhds_eq h3
    rw [← h4, eventually_map]
    filter_upwards [isOpen_ball.mem_nhds (by simp : (2 : ℂ) ∈ ball (2 : ℂ) (1 / 2))]
        with z hz using ⟨z, hz, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hfar : ∀ z : ℂ, 3 ≤ ‖z‖ → ε ≤ ‖G.ψ z - G.ψ 2‖ := fun z hz => by
    by_contra! h
    obtain ⟨z', h3, h4⟩ := hb (G.ψ z) (by rwa [mem_ball, dist_eq_norm])
    rw [mem_ball, dist_eq_norm] at h3
    have h5 := norm_sub_norm_le z' (2 : ℂ)
    have h6 := norm_sub_norm_le (2 : ℂ) z'
    rw [norm_sub_rev] at h6
    norm_num at h5 h6
    have h7 := G.ψ_inj (show 1 < ‖z'‖ by linarith) (show 1 < ‖z‖ by linarith) h4
    rw [h7] at h3 h5; linarith
  -- the reciprocal has a limit
  set h : ℂ → ℂ := fun ζ => (G.ψ ζ⁻¹ - G.ψ 2)⁻¹ with hh
  have hnear : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, 3 ≤ ‖ζ⁻¹‖ := (tendsto_norm_inv_nhdsNE_zero_atTop).eventually
      (eventually_ge_atTop 3)
  have hlim := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under (f := h)
      (c := 0) (by
      filter_upwards [hnear, self_mem_nhdsWithin] with ζ hζ hζ0
      have h3 : DifferentiableAt ℂ G.ψ ζ⁻¹ := G.ψ_diff.differentiableAt (hOo.mem_nhds (show 1 <
          ‖ζ⁻¹‖ by linarith))
      exact ((h3.comp ζ (differentiableAt_inv hζ0)).sub_const _).inv (norm_pos_iff.1 (hε.trans_le
          (hfar _ hζ)))) (by
      refine ⟨1 / ε + ‖h 0‖, eventually_map.2 ?_⟩
      filter_upwards [hnear] with ζ hζ
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [hh]; simp only []; rw [norm_inv, one_div]; exact inv_anti₀ hε (hfar _ hζ))
  set l := limUnder (𝓝[≠] (0 : ℂ)) h with hl
  by_cases hl0 : l = 0
  · rw [hl0] at hlim
    have h3 := hlim.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / (|M| + ‖G.ψ 2‖ + 1)
        by rw [norm_zero]; positivity))
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3.and hnear)
    refine ⟨max 2 (2 / r), by linarith [le_max_left 2 (2 / r)], fun z hz => ?_⟩
    have hz2 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨h5, h6⟩ := h4 ⟨show z⁻¹ ∈ ball (0 : ℂ) r by
      rw [mem_ball_zero_iff, norm_inv]
      have h7 : 2 / r ≤ ‖z‖ := (le_max_right _ _).trans hz
      rw [div_le_iff₀ hr] at h7
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith, inv_ne_zero hz0⟩
    simp only [hh, inv_inv] at h5 h6
    have h7 := hε.trans_le (hfar z h6)
    rw [norm_inv, one_div] at h5
    have h8 := (inv_lt_inv₀ h7 (by positivity)).1 h5
    have h9 := norm_sub_le (G.ψ z) (G.ψ 2)
    linarith [le_abs_self M]
  · -- a finite limit
    exfalso
    have h3 : Tendsto (fun ζ : ℂ => G.ψ ζ⁻¹) (𝓝[≠] 0) (𝓝 (l⁻¹ + G.ψ 2)) := by
      have := (hlim.inv₀ hl0).add_const (G.ψ 2)
      refine this.congr fun ζ => ?_
      simp only [hh, inv_inv]; ring
    set v := l⁻¹ + G.ψ 2 with hv
    have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hneg := (continuous_neg (G := ℂ)).tendsto 0
        rw [neg_zero] at hneg
        exact hneg.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ using neg_ne_zero.2 hζ
    have hsq : Tendsto (fun ζ : ℂ => ζ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by have := (continuous_pow (M := ℂ) 2).tendsto 0; rw
          [zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ζ hζ using pow_ne_zero 2 hζ
    have h4 : v = -v := by
      refine tendsto_nhds_unique (h3.comp hneg) (h3.neg.congr' ?_)
      filter_upwards [hnear] with ζ hζ
      simp only [Function.comp]
      rw [inv_neg, Rays.ψ_neg G (by linarith)]
    have h5 : v = v ^ 2 + G.c := by
      refine tendsto_nhds_unique (h3.comp hsq) (((h3.pow 2).add_const G.c).congr' ?_)
      filter_upwards [hnear] with ζ hζ
      simp only [Function.comp]
      rw [← inv_pow, G.ψ_f _ (by linarith), ArmLoop.f]
    have h6 : v = 0 := by linear_combination h4 / 2
    have h7 : G.c = 0 := by rw [h6] at h5; linear_combination -h5
    have h8 : G.w (1 + 1) = G.w 1 := by rw [G.w_succ, G.w_one, h7]; simp [ArmLoop.f]
    have h9 := Int.le_of_dvd one_pos (by have := (G.w_eq _ _).1 h8; simpa using this : ((G.D.k *
        G.D.nm : ℕ) : ℤ) ∣ 1)
    have h10 : 2 ≤ G.D.k * G.D.nm := G.two_le_n
    have : ((2 : ℕ) : ℤ) ≤ ((G.D.k * G.D.nm : ℕ) : ℤ) := by exact_mod_cast h10
    push_cast at this h9; linarith

/-- the strips of rays are closed -/
lemma strip_closed (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (a b : ℝ) :
    IsClosed {z | ∃ s θ, s₀ ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ} ∧
      ∀ y : ℂ,
        ∃ S : ℝ,
          {z | ∃ s θ, s₀ ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ} ∩ ball y 1 ⊆
            (fun x : ℝ × ℝ => pt G x.1 x.2) '' (Icc s₀ S ×ˢ Icc a b) :=
  by
  have key :
    ∀ y : ℂ,
      ∃ S : ℝ,
        {z | ∃ s θ, s₀ ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ} ∩ ball y 1 ⊆
          (fun x : ℝ × ℝ => pt G x.1 x.2) '' (Icc s₀ S ×ˢ Icc a b) :=
    fun y => by
    obtain ⟨R, hR, h⟩ := psi_infty G (‖y‖ + 1)
    refine ⟨Real.log R, ?_⟩
    rintro _ ⟨⟨s, θ, h1, h2, rfl⟩, h3⟩
    refine ⟨(s, θ), ⟨⟨h1, ?_⟩, h2⟩, rfl⟩
    by_contra! h4
    have h5 :=
      h (exp (s + 2 * π * θ * I))
        (by rw [Rays.exp_ray_norm]; exact ((Real.log_lt_iff_lt_exp (by linarith)).1 h4).le)
    rw [mem_ball, dist_eq_norm] at h3
    have h6 := norm_sub_norm_le (pt G s θ) y
    rw [pt] at h3 h6; linarith
  refine ⟨isClosed_of_closure_subset fun y hy => ?_, key⟩
  obtain ⟨S, hS⟩ := key y
  have hK : IsCompact ((fun x : ℝ × ℝ => pt G x.1 x.2) '' (Icc s₀ S ×ˢ Icc a b)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((pt_cont G).mono fun x hx => hs₀.trans hx.1.1)
  have h1 : y ∈ closure ({z | ∃ s θ, s₀ ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ} ∩ ball y 1) :=
    mem_closure_iff_nhds.2 fun U hU =>
      by
      obtain ⟨z, h1, h2⟩ :=
        mem_closure_iff_nhds.1 hy (U ∩ ball y 1) (inter_mem hU (ball_mem_nhds y one_pos))
      exact ⟨z, h1.1, h2, h1.2⟩
  obtain ⟨x, hx, rfl⟩ := closure_minimal hS hK.isClosed h1
  exact ⟨x.1, x.2, hx.1.1, hx.2, rfl⟩

lemma Ray_eq (θ : ℝ) : G.Ray θ = {z | ∃ s θ', 0 ≤ s ∧ θ' ∈ Icc θ θ ∧ z = pt G s θ'} := by
  ext z; constructor
  · rintro ⟨s, hs, h⟩; exact ⟨s, θ, hs, by simp, h⟩
  · rintro ⟨s, θ', hs, h, h'⟩
    obtain rfl : θ' = θ := by simpa using h
    exact ⟨s, hs, h'⟩

lemma Ray_closed (θ : ℝ) : IsClosed (G.Ray θ) := by rw [Ray_eq]; exact (strip_closed G 0 le_rfl θ
    θ).1

/-- the open strips are open -/
lemma strip_open (a b : ℝ) : IsOpen {z | ∃ s θ, 0 < s ∧ θ ∈ Ioo a b ∧ z = pt G s θ} :=
  by
  set O : Set ℂ := {y : ℂ | 0 < y.re ∧ y.im ∈ Ioo (2 * π * a) (2 * π * b)} with hO
  have hp := Real.two_pi_pos
  have h1 : {z | ∃ s θ, 0 < s ∧ θ ∈ Ioo a b ∧ z = pt G s θ} = (fun y => G.ψ (exp y)) '' O :=
    by
    ext z; constructor
    · rintro ⟨s, θ, h1, h2, rfl⟩
      exact ⟨s + 2 * π * θ * I, ⟨by simpa using h1, by
        simp only [mem_Ioo];
            constructor <;> simp <;> nlinarith [h2.1, h2.2]⟩,
          rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      refine
        ⟨y.re, y.im / (2 * π), h1,
          ⟨by rw [lt_div_iff₀ hp]; linarith [h2.1], by
            rw [div_lt_iff₀ hp]
            linarith [h2.2]⟩,
          ?_⟩
      rw [pt]; congr 2
      have h3 : 2 * π * (y.im / (2 * π)) = y.im := by field_simp
      have h4 : (2 * π * ((y.im / (2 * π) : ℝ) : ℂ) : ℂ) = y.im := by
        have := congrArg (fun x : ℝ => (x : ℂ)) h3; push_cast at this ⊢; exact this
      rw [h4, re_add_im]
  have o1 : IsOpen {y : ℂ | 0 < y.re} := isOpen_lt continuous_const continuous_re
  have hOo : IsOpen O := o1.inter (isOpen_Ioo.preimage continuous_im)
  have hOut : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  rw [h1, isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  have hy1 : exp y ∈ {z : ℂ | 1 < ‖z‖} := by
    rw [mem_ofPred_eq, norm_exp]
    exact Real.one_lt_exp_iff.2 hy.1
  have h2 :=
    (G.ψ_diff.analyticAt (hOut.mem_nhds hy1)).hasStrictDerivAt.comp y
      (hasStrictDerivAt_exp y)
  change _ ∈ 𝓝 ((G.ψ ∘ exp) y)
  rw [←
    h2.map_nhds_eq
      (mul_ne_zero (Koebe.deriv_ne_zero_of_injOn hOut G.ψ_diff G.ψ_inj hy1)
        (exp_ne_zero _))]
  exact image_mem_map (hOo.mem_nhds hy)

end Rays

end PartCap

section PartCap2

/-! ## 5. The boundary of the cap -/

section Cap
variable {C p : ℝ} (G : Rays C p)

/-- height and angle along the boundary of the cap -/
noncomputable def hgt (t : ℝ) : ℝ := min 1 (min (3 * t) (3 - 3 * t))
/-- Interpolate the angle on the middle third of the unit interval, holding the end angles fixed. -/
noncomputable def ang (a b t : ℝ) : ℝ := a + (b - a) * max 0 (min 1 (3 * t - 1))

/--
the boundary of the cap: up the ray of angle `a`, along the equipotential of height `1`, down the
ray of angle `b`
-/
noncomputable def capJ (a b t : ℝ) : ℂ :=
  pt G (hgt t) (ang a b t)

lemma hgt_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ hgt t :=
  le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2]))
lemma hgt_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < hgt t :=
  lt_min one_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2]))

lemma cap_cases {a b t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 3 ∧ hgt t = 3 * t ∧ ang a b t = a) ∨
      (1 / 3 ≤ t ∧ t ≤ 2 / 3 ∧ hgt t = 1 ∧ ang a b t = a + (b - a) * (3 * t - 1)) ∨
        (2 / 3 ≤ t ∧ hgt t = 3 - 3 * t ∧ ang a b t = b) :=
  by
  rcases le_total t (1 / 3) with h | h
  · left; refine ⟨h, ?_, ?_⟩
    · rw [hgt, min_eq_left (by linarith : 3 * t ≤ 3 - 3 * t), min_eq_right (by linarith)]
    · rw [ang, max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
  right
  rcases le_total t (2 / 3) with h' | h'
  · left; refine ⟨h, h', ?_, ?_⟩
    · rw [hgt, min_eq_left (le_min (by linarith) (by linarith))]
    · rw [ang, min_eq_right (by linarith), max_eq_right (by linarith)]
  · right; refine ⟨h', ?_, ?_⟩
    · rw [hgt, min_eq_right (by linarith : 3 - 3 * t ≤ 3 * t), min_eq_right (by linarith)]
    · rw [ang, min_eq_left (by linarith), max_eq_right zero_le_one]; ring

lemma ang_mem {a b t : ℝ} (hab : a ≤ b) : ang a b t ∈ Icc a b := by
  have h1 : 0 ≤ max 0 (min 1 (3 * t - 1)) := le_max_left _ _
  have h2 : max 0 (min 1 (3 * t - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> rw [ang] <;> nlinarith

lemma capJ_cont (a b : ℝ) : ContinuousOn (capJ G a b) (Icc 0 1) :=
  (pt_cont G).comp (f := fun t : ℝ => (hgt t, ang a b t)) (by unfold hgt ang; fun_prop)
    fun t ht => hgt_nonneg ht

/-- the interior of the cap: the points with nonzero winding number -/
def capI (a b : ℝ) : Set ℂ :=
  {z | (∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ z) ∧ wind (capJ G a b) z ≠ 0}

/-- the part of the open sector in the exterior -/
def strip (a b : ℝ) : Set ℂ := {z | ∃ s θ, 0 < s ∧ θ ∈ Ioo a b ∧ z = pt G s θ}

/-- **Two rays with a common landing point**, the hypotheses that are used -/
structure Two (a b : ℝ) : Prop where
  lt : a < b
  lt' : b < a + 1
  eq : G.ψ (ex a) = G.ψ (ex b)
  no : ∀ θ ∈ Ioo a b, G.ψ (ex θ) ≠ G.ψ (ex a)

lemma Two.of_cons {v : ℤ} {a b : ℝ} (hc : G.Cons v a b) : Two G a b :=
  ⟨hc.lt, hc.lt', hc.land_a.trans hc.land_b.symm, fun θ hθ => by rw [hc.land_a]; exact hc.no θ hθ⟩

lemma mem_ico' {a b θ : ℝ} (hl' : b < a + 1) (h : θ ∈ Icc a b) : θ ∈ Ico a (a + 1) :=
  ⟨h.1, h.2.trans_lt hl'⟩

lemma capJ_inj {a b : ℝ} (hl : a < b) (hl' : b < a + 1) : InjOn (capJ G a b) (Ico 0 1) :=
  by
  have key :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, capJ G a b t = capJ G a b t' → t = t' :=
    fun t ht t' ht' h =>
    by
    obtain ⟨h1, h2⟩ := pt_inj G (hgt_pos ht) (hgt_nonneg ht') h
    have h3 := ex_inj (mem_ico' hl' (ang_mem hl.le)) (mem_ico' hl' (ang_mem hl.le)) h2
    have hm : ∀ x : ℝ, a = a + (b - a) * (3 * x - 1) → x = 1 / 3 := fun x hx =>
      by
      have : (b - a) * (3 * x - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hm' : ∀ x : ℝ, b = a + (b - a) * (3 * x - 1) → x = 2 / 3 := fun x hx =>
      by
      have : (b - a) * (3 * x - 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rcases cap_cases (a := a) (b := b) (Ioo_subset_Icc_self ht) with ⟨k1, k2, k3⟩ |
            ⟨k1, k1', k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
          rcases cap_cases (a := a) (b := b) ht' with ⟨l1, l2, l3⟩ | ⟨l1, l1', l2, l3⟩ |
            ⟨l1, l2, l3⟩ <;>
        rw [k2, l2] at h1 <;>
      rw [k3, l3] at h3
    · linarith
    · linarith [hm _ h3]
    · linarith
    · linarith [hm _ h3.symm]
    · have h4 : (b - a) * (3 * t - 3 * t') = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h | h <;> linarith
    · linarith [hm' _ h3.symm]
    · linarith
    · linarith [hm' _ h3]
    · linarith
  intro t ht t' ht' h
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rcases eq_or_lt_of_le ht'.1 with h0' | h0'
    · rw [← h0, ← h0']
    · exact (key t' ⟨h0', ht'.2⟩ t (Ico_subset_Icc_self ht) h.symm).symm
  · exact key t ⟨h0, ht.2⟩ t' (Ico_subset_Icc_self ht') h

/-- the image of the curve -/
lemma capJ_image {a b : ℝ} (hl : a < b) :
    capJ G a b '' Icc 0 1 =
      {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc a b, (θ = a ∨ θ = b ∨ s = 1) ∧ z = pt G s θ} :=
  by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨hgt t, ⟨hgt_nonneg ht, min_le_left _ _⟩, ang a b t, ang_mem hl.le, ?_, rfl⟩
    rcases cap_cases (a := a) (b := b) ht with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro ⟨s, hs, θ, hθ, h, rfl⟩
    rcases h with rfl | rfl | rfl
    · refine ⟨s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      have h1 : hgt (s / 3) = s := by
        rw [hgt, min_eq_left (show 3 * (s / 3) ≤ 3 - 3 * (s / 3) by linarith [hs.2]),
          min_eq_right (show 3 * (s / 3) ≤ 1 by linarith [hs.2])];
        ring
      have h2 : ang θ b (s / 3) = θ := by
        rw [ang, max_eq_left ((min_le_right _ _).trans (by linarith [hs.2]))]; ring
      rw [capJ, h1, h2]
    · refine ⟨1 - s / 3, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      have h1 : hgt (1 - s / 3) = s := by
        rw [hgt,
          min_eq_right (show 3 - 3 * (1 - s / 3) ≤ 3 * (1 - s / 3) by linarith [hs.2]),
          min_eq_right (show 3 - 3 * (1 - s / 3) ≤ 1 by linarith [hs.2])];
        ring
      have h2 : ang a θ (1 - s / 3) = θ := by
        rw [ang, min_eq_left (by linarith [hs.2]), max_eq_right zero_le_one]; ring
      rw [capJ, h1, h2]
    · have h3 : 0 ≤ (θ - a) / (b - a) := div_nonneg (by linarith [hθ.1]) (by linarith)
      have h4 : (θ - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hθ.2]
      refine ⟨(1 + (θ - a) / (b - a)) / 3, ⟨by linarith, by linarith⟩, ?_⟩
      have h1 : hgt ((1 + (θ - a) / (b - a)) / 3) = 1 := by
        rw [hgt, min_eq_left (le_min (by linarith) (by linarith))]
      have h2 : ang a b ((1 + (θ - a) / (b - a)) / 3) = θ :=
        by
        rw [ang, min_eq_right (by linarith), max_eq_right (by linarith)]
        have : b - a ≠ 0 := by linarith
        field_simp; ring
      rw [capJ, h1, h2]

/-- a point of positive height off the curve -/
lemma capJ_off {a b : ℝ} (hl : a < b) (hl' : b < a + 1) {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ico a (a + 1)) (h : ¬(s ≤ 1 ∧ θ ∈ Icc a b ∧ (θ = a ∨ θ = b ∨ s = 1))) :
    ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G s θ := fun t ht he =>
  by
  have h1 : pt G s θ ∈ capJ G a b '' Icc 0 1 := ⟨t, ht, he⟩
  rw [capJ_image G hl] at h1
  obtain ⟨s', hs', θ', hθ', h2, h3⟩ := h1
  obtain ⟨rfl, h4⟩ := pt_inj G hs hs'.1 h3
  obtain rfl := ex_inj hθ (mem_ico' hl' hθ') h4
  exact h ⟨hs'.2, hθ', h2⟩

/-- a curve that is not high has winding number zero about the high points -/
lemma wind_high_of {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1)
    (hoff : ∀ z : ℂ, Real.exp 1 < ‖z‖ → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ G.ψ z) {z : ℂ}
    (hz : Real.exp 1 < ‖z‖) : wind J (G.ψ z) = 0 :=
  by
  have he := Real.exp_pos 1
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hJ).isBounded.exists_norm_le
  obtain ⟨S, hS, h2⟩ := psi_infty G (R + 1)
  have hconn : IsPreconnected (G.ψ '' {z : ℂ | Real.exp 1 < ‖z‖}) :=
    (far_conn he).2.image _ (G.ψ_cont.mono fun z hz => (h1e.trans hz).le)
  have hz' : Real.exp 1 < ‖((S + Real.exp 1 : ℝ) : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  rw [wind_const hJ h01 hconn (by rintro _ ⟨z, hz, rfl⟩ t ht; exact hoff z hz t ht)
      ⟨z, hz, rfl⟩ ⟨_, hz', rfl⟩]
  refine wind_far hJ h01 (fun t ht => hR _ ⟨t, ht, rfl⟩) ?_
  have :=
    h2 ((S + Real.exp 1 : ℝ) : ℂ)
      (by rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  linarith

/-- **the crossing of the cap**: a simple closed curve that runs along the equipotential of height
`1` as `capJ` does, with speed `κ`, and is not high, has
winding number `1` about points just below -/
lemma cap_cross {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) (hJi : InjOn J (Ico
    0 1))
    (hoff : ∀ z : ℂ, Real.exp 1 < ‖z‖ → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ G.ψ z) {a b κ : ℝ} (hl : a < b)
        (hκ : 1 ≤ κ)
    (hJκ : ∀ t ∈ Icc (0 : ℝ) 1, |κ * (t - 1 / 2)| ≤ 1 / 6 → J t = capJ G a b (κ * (t - 1 / 2)
        + 1 / 2)) :
    ∃ η ∈ Ioo (0 : ℝ) 1, wind J (pt G (1 - η) ((a + b) / 2)) = 1 := by
  set m := (a + b) / 2 with hm
  have hp := Real.pi_gt_three
  -- the crossing in the middle of the cap
  set u : ℂ → ℂ := fun ζ => 1 + ζ + 2 * π * m * I with hu
  have hun : ∀ ζ ∈ ball (0 : ℂ) 1, 1 < ‖exp (u ζ)‖ := fun ζ hζ => by
    rw [norm_exp, Real.one_lt_exp_iff]
    have h1 := (abs_lt.1 ((abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))).1
    simp [hu]; linarith
  set δ := min (1 / 2) (b - a) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hba : 0 < 6 * π * (b - a) * κ := mul_pos (mul_pos (by positivity) (by linarith))
      (by linarith)
  have hκ0 : 0 < κ := by linarith
  have hδ2' : κ * (δ / (6 * π * (b - a) * κ)) ≤ 1 / 6 := by
    have h0 : b - a ≠ 0 := by linarith
    have h1 : κ * (δ / (6 * π * (b - a) * κ)) = δ / (6 * π * (b - a)) := by field_simp
    have h2 : 0 < b - a := by linarith
    rw [h1, div_le_iff₀ (by positivity)]; nlinarith [min_le_right (1 / 2) (b - a)]
  have hδ2 : δ / (6 * π * (b - a) * κ) ≤ 1 / 6 :=
    by nlinarith [show 0 < δ / (6 * π * (b - a) * κ) by positivity]
  have hδ3 : 0 < δ / (6 * π * (b - a) * κ) := by positivity
  have hJm : J (1 / 2) = G.ψ (exp (u 0)) := by
    rw [hJκ (1 / 2) ⟨by norm_num, by norm_num⟩ (by simp), sub_self, mul_zero, zero_add]
    rcases cap_cases (a := a) (b := b) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ with ⟨h, -⟩ | ⟨-,
        -, h1, h2⟩ | ⟨h, -⟩
    · norm_num at h
    · rw [capJ, h1, h2, pt]; congr 2; simp only [hu, hm]; push_cast; ring
    · norm_num at h
  have hj := jump hJ h01 (Q := fun ζ => G.ψ (exp (u ζ))) hδ0 hδ1
    (G.ψ_diff.comp (by fun_prop) fun ζ hζ => hun ζ hζ) (fun ζ hζ ζ' hζ' h => by
      have h1 := G.ψ_inj (hun ζ hζ) (hun ζ' hζ') h
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
      have h2 : ζ = ζ' + n * (2 * π * I) := by simp only [hu] at hn; linear_combination hn
      have h3 := congrArg im h2
      simp at h3
      have h4 := abs_lt.1 ((abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
      have h5 := abs_lt.1 ((abs_im_le_norm ζ').trans_lt (mem_ball_zero_iff.1 hζ'))
      have a1 : (-1 : ℝ) < n := by by_contra! hc; nlinarith
      have a2 : (n : ℝ) < 1 := by by_contra! hc; nlinarith
      have b1 : -1 < n := by exact_mod_cast a1
      have b2 : n < 1 := by exact_mod_cast a2
      obtain rfl : n = 0 := by omega
      simpa using h2)
    (t₁ := 1 / 2 - δ / (6 * π * (b - a) * κ)) (t₂ := 1 / 2 + δ / (6 * π * (b - a) * κ))
        (by linarith) (by linarith) (by linarith)
    (y := fun t => 6 * π * (b - a) * κ * (t - 1 / 2)) (by fun_prop) (by field_simp; ring)
        (by field_simp; ring)
    (fun t ht => by
      have h1 : δ = 6 * π * (b - a) * κ * (δ / (6 * π * (b - a) * κ)) := by field_simp
      rw [abs_mul, abs_of_pos hba, h1]
      exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
          hba.le)
    (fun t ht => by
      have hk1 : |κ * (t - 1 / 2)| ≤ 1 / 6 := by
        rw [abs_mul, abs_of_pos hκ0]
        refine (mul_le_mul_of_nonneg_left ?_ hκ0.le).trans hδ2'
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hk2 := abs_le.1 hk1
      rw [hJκ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hk1]
      set x := κ * (t - 1 / 2) + 1 / 2 with hx
      rcases cap_cases (a := a) (b := b) (t := x) ⟨by linarith [hk2.1], by linarith [hk2.2]⟩
          with ⟨h, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨h, h1, h2⟩
      · have h3 : κ * (t - 1 / 2) = -(1 / 6) := by linarith [hk2.1]
        rw [capJ, h1, h2, hx, h3, pt, show 6 * π * (b - a) * κ * (t - 1 / 2) = 6 * π * (b - a)
            * (κ * (t - 1 / 2)) by ring, h3]; congr 2; simp only [hu, hm]; push_cast; ring
      · rw [capJ, h1, h2, hx, pt]; congr 2; simp only [hu, hm]; push_cast; ring
      · have h3 : κ * (t - 1 / 2) = 1 / 6 := by linarith [hk2.2]
        rw [capJ, h1, h2, hx, h3, pt, show 6 * π * (b - a) * κ * (t - 1 / 2) = 6 * π * (b - a)
            * (κ * (t - 1 / 2)) by ring, h3]; congr 2; simp only [hu, hm]; push_cast; ring)
    (fun t ht hto h => hto (by
      have h1 : t = 1 / 2 := by
        rcases eq_or_lt_of_le ht.2 with h2 | h2
        · rw [h2, ← h01, ← hJm] at h
          exact absurd (hJi ⟨le_rfl, one_pos⟩ ⟨by norm_num, by norm_num⟩ h) (by norm_num)
        · exact hJi ⟨ht.1, h2⟩ ⟨by norm_num, by norm_num⟩ (h.trans hJm.symm)
      rw [h1]; constructor <;> linarith))
  obtain ⟨η, ⟨-, h7⟩, h8, h9⟩ := (hj.and (Ioo_mem_nhdsGT one_pos)).exists
  have e1 : G.ψ (exp (u (-(η : ℂ)))) = pt G (1 - η) m :=
    by rw [pt]; congr 2; simp only [hu]; push_cast; ring
  have e2 := wind_high_of G hJ h01 hoff (z := exp (u (η : ℂ)))
      (by
        rw [norm_exp]
        apply Real.exp_lt_exp.2
        simpa [hu] using h8)
  rw [e1, e2, sub_zero] at h7
  exact ⟨η, ⟨h8, h9⟩, h7⟩

variable {G} {a b : ℝ} (hc : Two G a b)
include hc

namespace Two

omit hc in
lemma J0 : capJ G a b 0 = G.ψ (ex a) := by
  rcases cap_cases (a := a) (b := b) (t := 0) (by simp) with ⟨-, h1, h2⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [capJ, h1, h2, mul_zero, pt_zero]
  · norm_num at h
  · norm_num at h

omit hc in
lemma J1 : capJ G a b 1 = G.ψ (ex b) := by
  rcases cap_cases (a := a) (b := b) (t := 1) (by simp) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h1, h2⟩
  · norm_num at h
  · norm_num at h
  · rw [capJ, h1, h2, show (3 : ℝ) - 3 * 1 = 0 by norm_num, pt_zero]

lemma closed : capJ G a b 0 = capJ G a b 1 := by rw [J0, J1, hc.eq]

lemma mem_ico {θ : ℝ} (h : θ ∈ Icc a b) : θ ∈ Ico a (a + 1) := mem_ico' hc.lt' h
lemma inj : InjOn (capJ G a b) (Ico 0 1) := capJ_inj G hc.lt hc.lt'
lemma image :
    capJ G a b '' Icc 0 1 =
      {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ θ ∈ Icc a b, (θ = a ∨ θ = b ∨ s = 1) ∧ z = pt G s θ} :=
  capJ_image G hc.lt
lemma off {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ico a (a + 1))
    (h : ¬(s ≤ 1 ∧ θ ∈ Icc a b ∧ (θ = a ∨ θ = b ∨ s = 1))) :
    ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G s θ :=
  capJ_off G hc.lt hc.lt' hs hθ h

/-- the winding number about the points of height greater than `1` is zero -/
lemma wind_high {z : ℂ} (hz : Real.exp 1 < ‖z‖) :
    (∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ G.ψ z) ∧ wind (capJ G a b) (G.ψ z) = 0 :=
  by
  have he := Real.exp_pos 1
  have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hoff : ∀ z : ℂ, Real.exp 1 < ‖z‖ → ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ G.ψ z :=
    fun z hz =>
    by
    obtain ⟨θ, h1, h2⟩ := exists_pt (norm_pos_iff.1 (he.trans hz)) a
    have h3 : 1 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt (he.trans hz)).2 hz
    have := hc.off (s := Real.log ‖z‖) (by linarith) h1 fun h => by linarith [h.1]
    rwa [pt, h2] at this
  exact ⟨hoff z hz, wind_high_of G (capJ_cont G a b) hc.closed hoff hz⟩

/-- the winding number about the points of the exterior outside the sector is zero -/
lemma wind_other {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioo b (a + 1)) :
    (∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G s θ) ∧ wind (capJ G a b) (pt G s θ) = 0 :=
  by
  have hl := hc.lt
  have hoff : ∀ s : ℝ, 0 < s → ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G s θ := fun s hs =>
    hc.off hs ⟨by linarith [hθ.1], hθ.2⟩ fun h => by linarith [h.2.1.2, hθ.1]
  refine ⟨hoff s hs, ?_⟩
  have hconn : IsPreconnected ((fun s : ℝ => pt G s θ) '' Ioi 0) :=
    isPreconnected_Ioi.image _
      ((pt_cont G).comp (f := fun s : ℝ => (s, θ)) (by fun_prop) fun s (hs : 0 < s) =>
        show 0 ≤ s from hs.le)
  rw [wind_const (capJ_cont G a b) hc.closed hconn
      (by rintro _ ⟨s, hs, rfl⟩ t ht; exact hoff s hs t ht) ⟨s, hs, rfl⟩
      ⟨2, show (0 : ℝ) < 2 by norm_num, rfl⟩]
  exact (hc.wind_high (by rw [Rays.exp_ray_norm]; exact Real.exp_lt_exp.2 (by norm_num))).2

/-- **the winding number inside is `1`** -/
lemma wind_low {s θ : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo a b) :
    (∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G s θ) ∧ wind (capJ G a b) (pt G s θ) = 1 :=
  by
  have hl := hc.lt
  have hoff :
    ∀ x : ℝ × ℝ,
      x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b → ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G x.1 x.2 :=
    fun x hx =>
    hc.off hx.1.1 (hc.mem_ico (Ioo_subset_Icc_self hx.2)) fun h =>
      by
      rcases h.2.2 with h | h | h
      · linarith [hx.2.1]
      · linarith [hx.2.2]
      · linarith [hx.1.2]
  refine ⟨hoff (s, θ) ⟨hs, hθ⟩, ?_⟩
  have hconn :
    IsPreconnected ((fun x : ℝ × ℝ => pt G x.1 x.2) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo a b)) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
      ((pt_cont G).mono fun x hx => hx.1.1.le)
  obtain ⟨η, hη, h7⟩ :=
    cap_cross G (capJ_cont G a b) hc.closed hc.inj (fun z hz => (hc.wind_high hz).1) hl
      le_rfl fun t _ _ => by congr 1; ring
  rw [← h7]
  exact
    wind_const (capJ_cont G a b) hc.closed hconn
      (by rintro _ ⟨x, hx, rfl⟩ t ht; exact hoff x hx t ht) ⟨(s, θ), ⟨hs, hθ⟩, rfl⟩
      ⟨(1 - η, (a + b) / 2),
        ⟨⟨by simp only []; linarith [hη.2], by simp only []; linarith [hη.1]⟩, by
          simp only []; linarith, by simp only []; linarith⟩,
        rfl⟩

end Two
end Cap

end PartCap2

section PartCap3

/-! ## 6. The sector and the cap -/

/--
**Riemann mapping theorem with Carathéodory's theorem, for the inside of a Jordan curve.** PROVED
(`PlaneRest.jordanRiemann`; textbook: [Pom92, Theorem 2.6], with the Jordan curve
theorem): for a simple closed curve `J` and a point `z₀` about which it winds, there is a
homeomorphism `g` of the closed unit disk onto the curve with
its inside, holomorphic in the open disk, with `g 0 = z₀`; the inside is the set of the points off
the curve with nonzero winding number, and `g` maps
the circle onto the curve. -/
def JordanRiemann : Prop :=
  ∀ J : ℝ → ℂ,
    ContinuousOn J (Icc 0 1) →
      J 0 = J 1 →
        InjOn J (Ico 0 1) →
          ∀ z₀ : ℂ,
            (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z₀) →
              wind J z₀ ≠ 0 →
                ∃ g : ℂ → ℂ,
                  ContinuousOn g (closedBall 0 1) ∧
                    InjOn g (closedBall 0 1) ∧
                      DifferentiableOn ℂ g (ball 0 1) ∧
                        g 0 = z₀ ∧
                          g '' ball 0 1 =
                              {z | (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) ∧ wind J z ≠ 0} ∧
                            g '' sphere 0 1 = J '' Icc 0 1

/-- the winding number is constant near a point off the curve -/
lemma wind_near {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {z : ℂ}
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z) :
    ∀ᶠ y in 𝓝 z, (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ y) ∧ wind J y = wind J z :=
  by
  have hc := (isCompact_Icc.image_of_continuousOn hJ).isClosed
  obtain ⟨r, hr, h⟩ :=
    Metric.isOpen_iff.1 hc.isOpen_compl z (by rintro ⟨t, ht, he⟩; exact hz t ht he)
  have hoff : ∀ y ∈ ball z r, ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ y := fun y hy t ht he =>
    h hy ⟨t, ht, he⟩
  filter_upwards [ball_mem_nhds z hr] with y hy
  exact
    ⟨hoff y hy,
      wind_const hJ h01 (convex_ball z r).isPreconnected hoff hy (mem_ball_self hr)⟩

section Cap
variable {C p : ℝ} {G : Rays C p} {a b : ℝ} (hc : Two G a b)
include hc
namespace Two

/--
the landing points of the rays between are inside, unless they are the common landing point
-/
lemma wind_land {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    (∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G 0 θ) ∧ wind (capJ G a b) (pt G 0 θ) = 1 :=
  by
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ pt G 0 θ := fun t ht h =>
    by
    have h1 : pt G 0 θ ∈ capJ G a b '' Icc 0 1 := ⟨t, ht, h⟩
    rw [hc.image] at h1
    obtain ⟨s', hs', θ', -, h2, h3⟩ := h1
    rcases eq_or_lt_of_le hs'.1 with h0 | h0
    · rw [← h0, pt_zero, pt_zero] at h3
      rcases h2 with rfl | rfl | h2
      · exact hc.no θ hθ h3
      · exact hc.no θ hθ (h3.trans hc.eq.symm)
      · linarith
    · rw [pt_zero] at h3; exact pt_ne_zero G h0 h3.symm
  refine ⟨hoff, ?_⟩
  have h1 : Tendsto (fun s : ℝ => pt G s θ) (𝓝[>] 0) (𝓝 (pt G 0 θ)) := by
    rw [pt_zero]; exact Rays.ψ_ray_tendsto G θ
  obtain ⟨s, ⟨-, h2⟩, h3⟩ :=
    ((h1.eventually (wind_near (capJ_cont G a b) hc.closed hoff)).and
        (Ioo_mem_nhdsGT one_pos)).exists
  rw [← h2]; exact (hc.wind_low h3 hθ).2

/-- the curve lies on the rays and in the strip -/
lemma curve_sub {z : ℂ} (hz : z ∈ capJ G a b '' Icc 0 1) : z ∈ G.Ray a ∪ G.Ray b ∪ strip G a b := by
  rw [hc.image] at hz
  obtain ⟨s, hs, θ, hθ, h, rfl⟩ := hz
  rcases eq_or_lt_of_le hθ.1 with h1 | h1
  · exact Or.inl (Or.inl ⟨s, hs.1, by rw [h1]; rfl⟩)
  rcases eq_or_lt_of_le hθ.2 with h2 | h2
  · exact Or.inl (Or.inr ⟨s, hs.1, by rw [← h2]; rfl⟩)
  · rcases h with h | h | h
    · exact absurd h h1.ne'
    · exact absurd h h2.ne
    · exact Or.inr ⟨s, θ, by rw [h]; exact one_pos, ⟨h1, h2⟩, rfl⟩

lemma capI_open : IsOpen (capI G a b) :=
  isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [wind_near (capJ_cont G a b) hc.closed hz.1] with y hy using
      ⟨hy.1, by rw [hy.2]; exact hz.2⟩

/-- the inside does not meet the rays -/
lemma capI_ray {z : ℂ} (hz : z ∈ capI G a b) : z ∉ G.Ray a ∪ G.Ray b :=
  by
  have hl := hc.lt
  have key : ∀ θ ∈ Icc a b, (θ = a ∨ θ = b) → z ∉ G.Ray θ :=
    by
    rintro θ hθ h ⟨s, hs, rfl⟩
    rcases le_or_gt s 1 with h1 | h1
    · have : pt G s θ ∈ capJ G a b '' Icc 0 1 := by rw [hc.image]; exact ⟨s, ⟨hs, h1⟩, θ, hθ,
        by tauto, rfl⟩
      obtain ⟨t, ht, he⟩ := this
      exact hz.1 t ht he
    · exact hz.2 (hc.wind_high (by rw [Rays.exp_ray_norm]; exact Real.exp_lt_exp.2 h1)).2
  rintro (h | h)
  · exact key a ⟨le_rfl, hl.le⟩ (Or.inl rfl) h
  · exact key b ⟨hl.le, le_rfl⟩ (Or.inr rfl) h

lemma mid_mem : pt G 1 ((a + b) / 2) ∈ G.Sec a b :=
  by
  have hl := hc.lt; have hl' := hc.lt'
  refine mem_connectedComponentIn ?_
  rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
  · have :=
      ex_inj (a := a) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
        (pt_inj G one_pos hs h).2;
    linarith
  · have :=
      ex_inj (a := a) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (pt_inj G one_pos hs h).2;
    linarith

/-- the strip lies in the sector -/
lemma strip_sub : strip G a b ⊆ G.Sec a b :=
  by
  have hl := hc.lt; have hl' := hc.lt'
  have hconn :
    IsPreconnected ((fun x : ℝ × ℝ => pt G x.1 x.2) '' (Ioi (0 : ℝ) ×ˢ Ioo a b)) :=
    ((convex_Ioi _).prod (convex_Ioo _ _)).isPreconnected.image _
      ((pt_cont G).mono fun x hx => show 0 ≤ x.1 from le_of_lt (show 0 < x.1 from hx.1))
  have h1 :=
    hconn.subset_connectedComponentIn (F := (G.Ray a ∪ G.Ray b)ᶜ) (x :=
      pt G 1 ((a + b) / 2))
      ⟨(1, (a + b) / 2),
        ⟨show (0 : ℝ) < 1 from one_pos, by simp only []; linarith, by simp only []; linarith⟩,
        rfl⟩
      (by
        rintro _ ⟨x, hx, rfl⟩ (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
        · have :=
            ex_inj (hc.mem_ico (Ioo_subset_Icc_self hx.2)) ⟨le_rfl, by linarith⟩
              (pt_inj G hx.1 hs h).2;
          linarith [hx.2.1]
        · have :=
            ex_inj (hc.mem_ico (Ioo_subset_Icc_self hx.2)) ⟨by linarith, by linarith⟩
              (pt_inj G hx.1 hs h).2;
          linarith [hx.2.2])
  rintro _ ⟨s, θ, hs, hθ, rfl⟩
  exact h1 ⟨(s, θ), ⟨hs, hθ⟩, rfl⟩

/-- **the sector consists of the inside and the strip** -/
lemma sec_sub : G.Sec a b ⊆ capI G a b ∪ strip G a b :=
  by
  have hO : IsOpen (capI G a b ∪ strip G a b) := hc.capI_open.union (strip_open G a b)
  have hl := hc.lt
  refine
    sub_of_frontier isPreconnected_connectedComponentIn hO
      ⟨_, hc.mid_mem, Or.inr ⟨1, _, one_pos, ⟨by linarith, by linarith⟩, rfl⟩⟩
      fun z hz hf => ?_
  have hzK : z ∉ G.Ray a ∪ G.Ray b := connectedComponentIn_subset _ _ hz
  rw [frontier, hO.interior_eq, closure_union] at hf
  obtain ⟨h1, h2⟩ := hf
  rcases h1 with h1 | h1
  · by_cases hJ : z ∈ capJ G a b '' Icc 0 1
    · rcases hc.curve_sub hJ with h | h
      · exact hzK h
      · exact h2 (Or.inr h)
    · have h3 : ∀ t ∈ Icc (0 : ℝ) 1, capJ G a b t ≠ z := fun t ht h => hJ ⟨t, ht, h⟩
      obtain ⟨y, h4, h5⟩ :=
        mem_closure_iff_nhds.1 h1 _ (wind_near (capJ_cont G a b) hc.closed h3)
      exact h2 (Or.inl ⟨h3, by have := h4.2; rw [← this]; exact h5.2⟩)
  · obtain ⟨s, θ, hs, hθ, rfl⟩ :=
      closure_minimal (t := {z | ∃ s θ, 0 ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ})
        (by rintro _ ⟨s, θ, h1, h2, rfl⟩; exact ⟨s, θ, h1.le, Ioo_subset_Icc_self h2, rfl⟩)
        (strip_closed G 0 le_rfl a b).1 h1
    rcases eq_or_lt_of_le hθ.1 with h3 | h3
    · exact hzK (Or.inl ⟨s, hs, by rw [h3]; rfl⟩)
    rcases eq_or_lt_of_le hθ.2 with h4 | h4
    · exact hzK (Or.inr ⟨s, hs, by rw [← h4]; rfl⟩)
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0
      obtain ⟨h5, h6⟩ := hc.wind_land ⟨h3, h4⟩
      exact h2 (Or.inl ⟨h5, by rw [h6]; exact one_ne_zero⟩)
    · exact h2 (Or.inr ⟨s, θ, h0, ⟨h3, h4⟩, rfl⟩)

omit hc in
lemma sec_open : IsOpen (G.Sec a b) :=
  ((Ray_closed G a).union (Ray_closed G b)).isOpen_compl.connectedComponentIn

/-- **`sec_ray`** -/
theorem sec_ray {θ s : ℝ} (hs : 0 ≤ s) (h : pt G s θ ∈ G.Sec a b) :
    ∃ θ' ∈ Ioo a b, ex θ' = ex θ :=
  by
  have key : ∀ s : ℝ, 0 < s → pt G s θ ∈ G.Sec a b → ∃ θ' ∈ Ioo a b, ex θ' = ex θ :=
    fun s hs h =>
    by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos θ a
    rw [zsmul_eq_mul, mul_one] at hn
    have he : ex (θ + n) = ex θ := by rw [ex_add, ex_int, mul_one]
    refine ⟨θ + n, ?_, he⟩
    rw [← pt_congr G he] at h
    have hK : pt G s (θ + n) ∉ G.Ray a ∪ G.Ray b := connectedComponentIn_subset _ _ h
    have h1 : a < θ + n :=
      lt_of_le_of_ne hn.1 fun h => hK (Or.inl ⟨s, hs.le, by rw [h]; rfl⟩)
    refine ⟨h1, ?_⟩
    by_contra! h2
    have h3 : b < θ + n :=
      lt_of_le_of_ne h2 fun h => hK (Or.inr ⟨s, hs.le, by rw [h]; rfl⟩)
    rcases hc.sec_sub h with h4 | ⟨s', θ', h4, h5, h6⟩
    · exact h4.2 (hc.wind_other hs ⟨h3, hn.2⟩).2
    · have := ex_inj hn (hc.mem_ico (Ioo_subset_Icc_self h5)) (pt_inj G hs h4.le h6).2
      linarith [h5.2]
  rcases eq_or_lt_of_le hs with h0 | h0
  · subst h0
    have h1 : Tendsto (fun s : ℝ => pt G s θ) (𝓝[>] 0) (𝓝 (pt G 0 θ)) := by
      rw [pt_zero]; exact Rays.ψ_ray_tendsto G θ
    obtain ⟨s, h2, h3⟩ :=
      ((h1.eventually ((sec_open (G := G) (a := a) (b := b)).mem_nhds h)).and
          self_mem_nhdsWithin).exists
    exact key s h3 h2
  · exact key s h0 h

/-- the inside lies in the sector, given that it is connected -/
lemma capI_sub (hJR : JordanRiemann) : capI G a b ⊆ G.Sec a b :=
  by
  have hl := hc.lt
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := hc.wind_low (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hm
  obtain ⟨g, g1, -, -, -, g5, -⟩ :=
    hJR _ (capJ_cont G a b) hc.closed hc.inj _ h1 (by rw [h2]; exact one_ne_zero)
  have hconn : IsPreconnected (capI G a b) :=
    by
    have := (convex_ball (0 : ℂ) 1).isPreconnected.image g (g1.mono ball_subset_closedBall)
    rwa [g5] at this
  have h3 : pt G (1 / 2) ((a + b) / 2) ∈ G.Sec a b :=
    hc.strip_sub ⟨_, _, by norm_num, hm, rfl⟩
  have h4 :=
    hconn.subset_connectedComponentIn (F := (G.Ray a ∪ G.Ray b)ᶜ)
      ⟨h1, by rw [h2]; exact one_ne_zero⟩ fun z hz => hc.capI_ray hz
  rw [← connectedComponentIn_eq h3] at h4; exact h4

/-- **`P₀` is the inside of the curve** -/
theorem P₀_eq (hJR : JordanRiemann) : G.P₀ a b = capI G a b :=
  by
  have h1e := Real.exp_pos 1
  ext z; constructor
  · rintro ⟨h1, h2⟩
    rcases hc.sec_sub h1 with h | ⟨s, θ, hs, hθ, rfl⟩
    · exact h
    · have hs1 : s < 1 := by
        by_contra! h; exact
          h2 ⟨_, by rw [mem_ofPred_eq, Rays.exp_ray_norm]; exact Real.exp_le_exp.2 h, rfl⟩
      obtain ⟨h3, h4⟩ := hc.wind_low ⟨hs, hs1⟩ hθ
      exact ⟨h3, by rw [h4]; exact one_ne_zero⟩
  · intro hz
    refine ⟨hc.capI_sub hJR hz, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have hy : Real.exp 1 ≤ ‖y‖ := hy
    rcases eq_or_lt_of_le hy with h | h
    · obtain ⟨θ, h1, h2⟩ := exists_pt (norm_pos_iff.1 (h1e.trans_le hy)) a
      have h3 : pt G 1 θ = G.ψ y := by rw [← h, Real.log_exp] at h2; rw [pt, h2]
      rcases le_or_gt θ b with h4 | h4
      · have : pt G 1 θ ∈ capJ G a b '' Icc 0 1 := by
          rw [hc.image]
          exact ⟨1, by simp, θ, ⟨h1.1, h4⟩, by simp, rfl⟩
        obtain ⟨t, ht, h5⟩ := this
        exact hz.1 t ht (h5.trans h3)
      · have := (hc.wind_other one_pos ⟨h4, h1.2⟩).2
        rw [h3] at this; exact hz.2 this
    · exact hz.2 (hc.wind_high h).2

end Two

/-- **`IsCap`** for a point of `P₀` in place of `w₁` -/
theorem exists_cap (hJR : JordanRiemann) {z₀ : ℂ} (hz₀ : z₀ ∈ G.P₀ a b) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g (closedBall 0 1) ∧
        InjOn g (closedBall 0 1) ∧
          DifferentiableOn ℂ g (ball 0 1) ∧
            g 0 = z₀ ∧
              g '' ball 0 1 = G.P₀ a b ∧
                g '' sphere 0 1 =
                  {z |
                    ∃ s ∈ Icc (0 : ℝ) 1,
                      ∃ θ ∈ Icc a b, (θ = a ∨ θ = b ∨ s = 1) ∧ z = pt G s θ} :=
  by
  rw [hc.P₀_eq hJR] at hz₀ ⊢
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ :=
    hJR _ (capJ_cont G a b) hc.closed hc.inj _ hz₀.1 hz₀.2
  exact ⟨g, g1, g2, g3, g4, g5, g6.trans hc.image⟩

omit hc in
/-- a map on a compact image is continuous if its composition is -/
lemma cont_image {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {g : X → ℂ}
    (hg : ContinuousOn g K) {L : ℂ → ℂ} (hL : ContinuousOn (fun x => L (g x)) K) :
    ContinuousOn L (g '' K) :=
  by
  rw [continuousOn_iff_isClosed]
  intro t ht
  have h1 : IsCompact (g '' (K ∩ (fun x => L (g x)) ⁻¹' t)) :=
    by
    obtain ⟨u, hu, h⟩ := continuousOn_iff_isClosed.1 hL t ht
    rw [inter_comm, h, inter_comm]
    exact (hK.inter_right hu).image_of_continuousOn (hg.mono inter_subset_left)
  refine ⟨_, h1.isClosed, ?_⟩
  ext z; constructor
  · rintro ⟨h2, x, hx, rfl⟩; exact ⟨⟨x, ⟨hx, h2⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, h2⟩, rfl⟩, h3⟩; exact ⟨h2, h3⟩

/-- **`sec_log`**: the closed sector is simply connected -/
theorem Two.sec_log (hJR : JordanRiemann) {q : ℂ} (hq : q ∉ G.Sec a b ∪ (G.Ray a ∪ G.Ray b))
    : ∃ L : ℂ → ℂ,
    ContinuousOn L (G.Sec a b ∪ (G.Ray a ∪ G.Ray b)) ∧ ∀ z ∈ G.Sec a b ∪ (G.Ray a ∪ G.Ray b),
        exp (L z) = z - q := by
  classical
  have hl := hc.lt; have hl' := hc.lt'
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := hc.wind_low (s := 1 / 2) ⟨by norm_num, by norm_num⟩ hm
  obtain ⟨g, g1, g2, -, -, g5, g6⟩ := hJR _ (capJ_cont G a b) hc.closed hc.inj _ h1 (by
      rw [h2]; exact one_ne_zero)
  set A : Set ℂ := g '' closedBall 0 1 with hA
  set T : Set ℂ := {z | ∃ s θ, 1 ≤ s ∧ θ ∈ Icc a b ∧ z = pt G s θ} with hT
  have hAe : A = capI G a b ∪ capJ G a b '' Icc 0 1 :=
    by rw [hA, ← ball_union_sphere, image_union, g5, g6]; rfl
  -- the two pieces cover the closed sector and lie in it
  have hAS : A ⊆ G.Sec a b ∪ (G.Ray a ∪ G.Ray b) := by
    rw [hAe]; rintro z (h | h)
    · exact Or.inl (hc.capI_sub hJR h)
    · rcases hc.curve_sub h with h | h
      · exact Or.inr h
      · exact Or.inl (hc.strip_sub h)
  have hTS : T ⊆ G.Sec a b ∪ (G.Ray a ∪ G.Ray b) := by
    rintro _ ⟨s, θ, hs, hθ, rfl⟩
    rcases eq_or_lt_of_le hθ.1 with h3 | h3
    · exact Or.inr (Or.inl ⟨s, by linarith, by rw [h3]; rfl⟩)
    rcases eq_or_lt_of_le hθ.2 with h4 | h4
    · exact Or.inr (Or.inr ⟨s, by linarith, by rw [← h4]; rfl⟩)
    · exact Or.inl (hc.strip_sub ⟨s, θ, by linarith, ⟨h3, h4⟩, rfl⟩)
  have hSA : G.Sec a b ∪ (G.Ray a ∪ G.Ray b) ⊆ A ∪ T := by
    have key : ∀ s θ, 0 ≤ s → θ ∈ Icc a b → (θ = a ∨ θ = b) → pt G s θ ∈ A ∪ T :=
        fun s θ hs hθ h => by
      rcases le_or_gt s 1 with h1 | h1
      · left; rw [hAe]; right; rw [hc.image]; exact ⟨s, ⟨hs, h1⟩, θ, hθ, by tauto, rfl⟩
      · exact Or.inr ⟨s, θ, h1.le, hθ, rfl⟩
    rintro z (h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases hc.sec_sub h with h | ⟨s, θ, hs, hθ, rfl⟩
      · left; rw [hAe]; exact Or.inl h
      · rcases lt_or_ge s 1 with h1 | h1
        · obtain ⟨h3, h4⟩ := hc.wind_low ⟨hs, h1⟩ hθ
          left; rw [hAe]; exact Or.inl ⟨h3, by rw [h4]; exact one_ne_zero⟩
        · exact Or.inr ⟨s, θ, h1, Ioo_subset_Icc_self hθ, rfl⟩
    · exact key s a hs ⟨le_rfl, hl.le⟩ (Or.inl rfl)
    · exact key s b hs ⟨hl.le, le_rfl⟩ (Or.inr rfl)
  -- the logarithm on the inside
  obtain ⟨ℓ, hℓ, hℓe⟩ := exists_log_disk g1 (w := q) fun x hx h => hq (hAS ⟨x,
      mem_closedBall_zero_iff.2 hx, h⟩)
  set L₁ : ℂ → ℂ := fun z => ℓ (Function.invFunOn g (closedBall 0 1) z) with hL₁
  have hL₁g : ∀ x ∈ closedBall (0 : ℂ) 1, L₁ (g x) = ℓ x := fun x hx => by simp only [hL₁]; rw
      [g2.leftInvOn_invFunOn hx]
  have hL₁c : ContinuousOn L₁ A := cont_image (isCompact_closedBall 0 1) g1 (hℓ.congr hL₁g)
  have hL₁e : ∀ z ∈ A, exp (L₁ z) = z - q := by
    rintro _ ⟨x, hx, rfl⟩; rw [hL₁g x hx]; exact hℓe x (mem_closedBall_zero_iff.1 hx)
  -- the logarithm on the strip
  obtain ⟨E, hEc, hEe⟩ : ∃ E : ℝ × ℝ → ℂ, ContinuousOn E (Ici 1 ×ˢ Icc a b) ∧ ∀ x ∈ Ici (1 : ℝ)
      ×ˢ Icc a b, exp (E x) = pt G x.1 x.2 - q := by
    set ret : ℝ × ℝ → ℝ × ℝ := fun x => (max 1 x.1, max a (min b x.2)) with hret
    have hrc : Continuous ret := by fun_prop
    have hrm : ∀ x, ret x ∈ Ici (1 : ℝ) ×ˢ Icc a b := fun x => ⟨show 1 ≤ max 1 x.1 from
        le_max_left _ _, le_max_left _ _, max_le hl.le (min_le_left _ _)⟩
    have hsc : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
      have : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
      unfold IsSimplyConnected; infer_instance
    have hcont : Continuous fun x => pt G (ret x).1 (ret x).2 - q :=
      ((pt_cont G).comp_continuous hrc fun x => show 0 ≤ (ret x).1 from zero_le_one.trans (show 1
          ≤ (ret x).1 from (hrm x).1)).sub continuous_const
    obtain ⟨L, h3, h4⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ × ℝ) (U := univ)
        hsc isOpen_univ
      (g := fun x => pt G (ret x).1 (ret x).2 - q) hcont.continuousOn (by
        rintro ⟨x, -, hx⟩; exact hq (hTS ⟨_, _, (hrm x).1, (hrm x).2, (sub_eq_zero.1 hx).symm⟩))
    refine ⟨L, h3.mono (subset_univ _), fun x hx => ?_⟩
    have hrx : ret x = x := by
      have h5 : (1 : ℝ) ≤ x.1 := hx.1
      simp only [hret]; rw [max_eq_right h5, min_eq_right hx.2.2, max_eq_right hx.2.1]
    have := h4 (mem_univ x)
    simp only [Function.comp, hrx] at this; exact this
  have hinj : InjOn (fun x : ℝ × ℝ => pt G x.1 x.2) (Ici 1 ×ˢ Icc a b) := fun x hx y hy h => by
    have h3 : (1 : ℝ) ≤ x.1 := hx.1
    have h4 : (1 : ℝ) ≤ y.1 := hy.1
    obtain ⟨h5, h6⟩ := pt_inj G (by linarith) (by linarith) h
    exact Prod.ext h5 (ex_inj (hc.mem_ico hx.2) (hc.mem_ico hy.2) h6)
  set L₂ : ℂ → ℂ := fun z => E (Function.invFunOn (fun x : ℝ × ℝ => pt G x.1 x.2)
      (Ici 1 ×ˢ Icc a b) z) with hL₂
  have hL₂g : ∀ x ∈ Ici (1 : ℝ) ×ˢ Icc a b, L₂ (pt G x.1 x.2) = E x := fun x hx => by
    simp only [hL₂]; exact congrArg E (hinj.leftInvOn_invFunOn hx)
  have hL₂e : ∀ z ∈ T, exp (L₂ z) = z - q := by
    rintro _ ⟨s, θ, hs, hθ, rfl⟩; rw [hL₂g (s, θ) ⟨hs, hθ⟩]; exact hEe (s, θ) ⟨hs, hθ⟩
  have hL₂c : ContinuousOn L₂ T := fun y hy => by
    obtain ⟨S, hS⟩ := (strip_closed G 1 zero_le_one a b).2 y
    have hsub : Icc 1 S ×ˢ Icc a b ⊆ Ici (1 : ℝ) ×ˢ Icc a b := prod_mono_left Icc_subset_Ici_self
    have h3 : ContinuousOn L₂ ((fun x : ℝ × ℝ => pt G x.1 x.2) '' (Icc 1 S ×ˢ Icc a b)) :=
      cont_image (isCompact_Icc.prod isCompact_Icc) ((pt_cont G).mono fun x hx =>
          zero_le_one.trans hx.1.1)
        ((hEc.mono hsub).congr fun x hx => hL₂g x (hsub hx))
    have h4 : ContinuousWithinAt L₂ (T ∩ ball y 1) y := (h3 y (hS ⟨hy, mem_ball_self
        one_pos⟩)).mono hS
    exact (continuousWithinAt_inter (ball_mem_nhds y one_pos)).1 h4
  -- they differ by a constant on the cap
  set c₀ := L₁ (pt G 1 a) - L₂ (pt G 1 a) with hc₀
  have hcapA : ∀ θ ∈ Icc a b, pt G 1 θ ∈ A := fun θ hθ => by
    rw [hAe]; right; rw [hc.image]; exact ⟨1, by simp, θ, hθ, by simp, rfl⟩
  have hcap : ∀ θ ∈ Icc a b, L₁ (pt G 1 θ) = L₂ (pt G 1 θ) + c₀ := fun θ hθ => by
    have hptc : ContinuousOn (fun θ : ℝ => pt G 1 θ) (Icc a b) :=
      (pt_cont G).comp (f := fun θ : ℝ => ((1 : ℝ), θ)) (by fun_prop) fun θ _ => show (0 : ℝ)
          ≤ 1 from zero_le_one
    have hTm : ∀ θ ∈ Icc a b, pt G 1 θ ∈ T := fun θ hθ => ⟨1, θ, le_rfl, hθ, rfl⟩
    have h3 := log_unique isPreconnected_Icc (hL₁c.comp hptc hcapA) (hL₂c.comp hptc hTm)
      (fun θ hθ => by simp only [Function.comp]; rw [hL₁e _ (hcapA θ hθ), hL₂e _ (hTm θ hθ)])
          (left_mem_Icc.2 hl.le) hθ
    simp only [Function.comp] at h3
    rw [hc₀]; linear_combination h3
  have hinter : ∀ z ∈ A, z ∈ T → L₁ z = L₂ z + c₀ := by
    rintro _ hz ⟨s, θ, hs, hθ, rfl⟩
    rcases eq_or_lt_of_le hs with h3 | h3
    · rw [← h3]; exact hcap θ hθ
    · exfalso
      obtain ⟨h4, h5⟩ := hc.wind_high (z := exp (s + 2 * π * θ * I))
          (by rw [Rays.exp_ray_norm]; exact Real.exp_lt_exp.2 h3)
      rw [hAe] at hz
      rcases hz with h | ⟨t, ht, h⟩
      · exact h.2 h5
      · exact h4 t ht h
  have hc₀e : exp c₀ = 1 := by
    have ha := left_mem_Icc.2 hl.le
    have hTa : pt G 1 a ∈ T := ⟨1, a, le_rfl, ha, rfl⟩
    rw [hc₀, exp_sub, hL₁e _ (hcapA a ha), hL₂e _ hTa, div_self (sub_ne_zero.2 fun h => hq
        (by rw [← h]; exact hTS hTa))]
  refine ⟨fun z => if z ∈ A then L₁ z else L₂ z + c₀, ?_, fun z hz => ?_⟩
  · refine ContinuousOn.mono ?_ hSA
    refine ContinuousOn.union_of_isClosed (hL₁c.congr fun z hz => ite_eq_left hz)
        ((hL₂c.add (continuousOn_const (c := c₀))).congr fun z hz => ?_)
      ((isCompact_closedBall 0 1).image_of_continuousOn g1).isClosed (strip_closed G 1 zero_le_one
          a b).1
    by_cases h : z ∈ A
    · simp only [h, ite_true]; exact hinter z h hz
    · simp only [h, ite_false]; rfl
  · by_cases h : z ∈ A
    · simp only [h, ite_true]; exact hL₁e z h
    · simp only [h, ite_false]
      rw [exp_add, hc₀e, mul_one]; exact hL₂e z ((hSA hz).resolve_left h)

end Cap

end PartCap3

section PartOrd

/-! ## 7. The order of the rays -/

section Ord
variable {C p : ℝ} (G : Rays C p)

/-- the point of modulus `r` and internal angle `x` of the closed basin `D₁` -/
noncomputable def bt (r x : ℝ) : ℂ := G.β 1 (r * ex x)

lemma bt_norm {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖(r : ℂ) * ex x‖ = r := by
  rw [norm_mul, norm_ex, mul_one, norm_real, Real.norm_of_nonneg hr]

/--
the loop: out along the arm and the ray of angle `a`, along the equipotential to the ray of angle
`θ`, and back along it and the internal ray of angle `φ`
-/
noncomputable def ordJ (a θ φ t : ℝ) : ℂ :=
  if t ≤ 1 / 5 then bt G (5 * t) 0
  else if t ≤ 4 / 5 then capJ G a θ ((5 * t - 1) / 3) else bt G (5 - 5 * t) φ

/-- the data: `θ ∈ (a, a + 1)` lands at internal angle `φ`, `a` at internal angle `0` -/
structure OrdD (a θ φ : ℝ) : Prop where
  lt : a < θ
  lt' : θ < a + 1
  φ0 : 0 < φ
  φ1 : φ < 1
  la : G.ψ (ex a) = G.β 1 1
  lθ : G.ψ (ex θ) = G.β 1 (ex φ)

variable {G} {a θ φ : ℝ} (D : OrdD G a θ φ)
include D
namespace OrdD

omit D in
lemma cases {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1) :
    (t ≤ 1 / 5 ∧ ordJ G a θ φ t = bt G (5 * t) 0) ∨
      ((1 / 5 < t ∧ t ≤ 4 / 5) ∧ ordJ G a θ φ t = capJ G a θ ((5 * t - 1) / 3)) ∨
        (4 / 5 < t ∧ ordJ G a θ φ t = bt G (5 - 5 * t) φ) :=
  by
  rcases le_or_gt t (1 / 5) with h | h
  · left; exact ⟨h, by rw [ordJ, ite_eq_left h]⟩
  right
  rcases le_or_gt t (4 / 5) with h' | h'
  · left; exact ⟨⟨h, h'⟩, by rw [ordJ, ite_eq_right (not_le.2 h), ite_eq_left h']⟩
  · right; exact ⟨h', by rw [ordJ, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h')]⟩

lemma cap0 : capJ G a θ 0 = G.β 1 1 := by rw [Two.J0, D.la]
lemma cap1 : capJ G a θ 1 = G.β 1 (ex φ) := by rw [Two.J1, D.lθ]

omit D in
lemma bt_cont (x : ℝ) : ContinuousOn (fun r : ℝ => bt G r x) (Icc 0 1) :=
  (G.β_cont 1).comp (by fun_prop) fun r hr =>
    mem_closedBall_zero_iff.2 (by rw [bt_norm hr.1]; exact hr.2)

lemma cont : ContinuousOn (ordJ G a θ φ) (Icc 0 1) :=
  by
  have h1 : ContinuousOn (ordJ G a θ φ) (Icc 0 (1 / 5)) :=
    ((bt_cont (G := G) 0).comp (f := fun t : ℝ => 5 * t) (by fun_prop) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t ht => by rw [ordJ, ite_eq_left ht.2]; rfl
  have h2 : ContinuousOn (ordJ G a θ φ) (Icc (1 / 5) (4 / 5)) :=
    ((capJ_cont G a θ).comp (f := fun t : ℝ => (5 * t - 1) / 3) (by fun_prop) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t ht => by
      simp only [Function.comp]
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [ordJ, ite_eq_left h.ge, ← h, show ((5 : ℝ) * (1 / 5) - 1) / 3 = 0 by norm_num,
          D.cap0, bt, ex_zero];
        norm_num
      · rw [ordJ, ite_eq_right (not_le.2 h), ite_eq_left ht.2]
  have h3 : ContinuousOn (ordJ G a θ φ) (Icc (4 / 5) 1) :=
    ((bt_cont (G := G) φ).comp (f := fun t : ℝ => 5 - 5 * t) (by fun_prop) fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr
      fun t ht => by
      simp only [Function.comp]
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [ordJ, ite_eq_right (by linarith), ite_eq_left h.ge, ← h,
          show ((5 : ℝ) * (4 / 5) - 1) / 3 = 1 by norm_num, D.cap1, bt];
        norm_num
      · rw [ordJ, ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]
  have h4 := (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc)
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h4
  have h5 := h4.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h5

omit D in
lemma closed : ordJ G a θ φ 0 = ordJ G a θ φ 1 := by
  rw [ordJ, ordJ, ite_eq_left (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), bt, bt];
  norm_num

/-- a point of the cap curve in the closed basin is an end -/
lemma cap_basin {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : ℂ} (hy : ‖y‖ ≤ 1)
    (h : capJ G a θ s = G.β 1 y) : (s = 0 ∧ y = 1) ∨ (s = 1 ∧ y = ex φ) :=
  by
  have hy' := mem_closedBall_zero_iff.2 hy
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · left; refine ⟨h0.symm, ?_⟩
    rw [← h0, D.cap0] at h
    exact (G.β_inj 1 (by simp) hy' h).symm
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · right; refine ⟨h1, ?_⟩
    rw [h1, D.cap1] at h
    exact (G.β_inj 1 (mem_closedBall_zero_iff.2 (norm_ex φ).le) hy' h).symm
  · exact
      absurd h
        ((G.ψ_out _
              (by rw [Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 (hgt_pos ⟨h0, h1⟩))).2
          1 y hy)

lemma exφ : ex φ ≠ 1 := Rays.ex_ne_one D.φ0 D.φ1

/-- the points of the closed basin on the loop -/
lemma on_basin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : ℂ} (hy : ‖y‖ ≤ 1)
    (h : ordJ G a θ φ t = G.β 1 y) :
    (t ≤ 1 / 5 ∧ y = (5 * t : ℝ) * ex 0) ∨ (4 / 5 ≤ t ∧ y = (5 - 5 * t : ℝ) * ex φ) :=
  by
  have hy' := mem_closedBall_zero_iff.2 hy
  rcases cases (G := G) (a := a) (θ := θ) (φ := φ) ht with ⟨h1, h2⟩ | ⟨⟨h1, h1'⟩, h2⟩ |
      ⟨h1, h2⟩ <;>
    rw [h2] at h
  · left;
    exact
      ⟨h1,
        (G.β_inj 1
            (mem_closedBall_zero_iff.2 (by rw [bt_norm (by linarith [ht.1])]; linarith)) hy'
            h).symm⟩
  · rcases D.cap_basin ⟨by linarith, by linarith⟩ hy h with ⟨h3, -⟩ | ⟨h3, h4⟩
    · linarith
    · right; refine ⟨by linarith, ?_⟩
      rw [h4, show t = 4 / 5 by linarith]; norm_num
  · right;
    exact
      ⟨h1.le,
        (G.β_inj 1
            (mem_closedBall_zero_iff.2 (by rw [bt_norm (by linarith [ht.2])]; linarith)) hy'
            h).symm⟩

lemma inj : InjOn (ordJ G a θ φ) (Ico 0 1) := by
  -- the points of the basin
  have key : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, (t ≤ 1 / 5 ∨ 4 / 5 < t) → ordJ G a θ φ t =
      ordJ G a θ φ t' → t = t' := fun t ht t' ht' hr h => by
    obtain ⟨r, x, hr0, hr1, hJ, hrx⟩ : ∃ r x : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ordJ G a θ φ t =
        bt G r x ∧ ((t ≤ 1 / 5 ∧ r = 5 * t ∧ x = 0) ∨ (4 / 5 < t ∧ r = 5 - 5 * t ∧ x = φ)) := by
      rcases cases (G := G) (a := a) (θ := θ) (φ := φ) (Ico_subset_Icc_self ht) with ⟨h1, h2⟩
          | ⟨⟨h1, h1'⟩, -⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, by linarith [ht.1], by linarith, h2, Or.inl ⟨h1, rfl, rfl⟩⟩
      · rcases hr with h | h <;> linarith
      · exact ⟨_, _, by linarith [ht.2], by linarith, h2, Or.inr ⟨h1, rfl, rfl⟩⟩
    have h3 := D.on_basin (Ico_subset_Icc_self ht') (y := r * ex x) (by rw [bt_norm hr0]; exact
        hr1) (h.symm.trans hJ)
    have hph : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → (r : ℂ) * ex 0 = r' * ex φ → r = 0 ∧ r' = 0 :=
        fun r r' h1 h2 h3 => by
      have h4 := congrArg norm h3
      rw [bt_norm h1, bt_norm h2] at h4
      subst h4
      by_contra hcon
      have h5 : (r : ℂ) ≠ 0 := by intro h; have : r = 0 := by exact_mod_cast h
                                  exact hcon ⟨this, this⟩
      exact D.exφ ((mul_left_cancel₀ h5 h3).symm.trans ex_zero)
    have hn : ∀ r r' x : ℝ, 0 ≤ r → 0 ≤ r' → (r : ℂ) * ex x = r' * ex x → r = r' :=
        fun r r' x h1 h2 h3 => by
      have h4 := congrArg norm h3; rwa [bt_norm h1, bt_norm h2] at h4
    rcases hrx with ⟨k1, rfl, rfl⟩ | ⟨k1, rfl, rfl⟩ <;> rcases h3 with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · linarith [hn _ _ _ hr0 (by linarith [ht'.1]) l2]
    · linarith [(hph _ _ hr0 (by linarith [ht'.2]) l2).2, ht'.2]
    · linarith [(hph _ _ (by linarith [ht'.1]) hr0 l2.symm).2, ht.2]
    · linarith [hn _ _ _ hr0 (by linarith [ht'.2]) l2]
  intro t ht t' ht' h
  by_cases h1 : t ≤ 1 / 5 ∨ 4 / 5 < t
  · exact key t ht t' ht' h1 h
  by_cases h2 : t' ≤ 1 / 5 ∨ 4 / 5 < t'
  · exact (key t' ht' t ht h2 h.symm).symm
  push Not at h1 h2
  rcases cases (G := G) (a := a) (θ := θ) (φ := φ) (Ico_subset_Icc_self ht) with ⟨k1, -⟩ | ⟨-, k2⟩
      | ⟨k1, -⟩
  · linarith
  · rcases cases (G := G) (a := a) (θ := θ) (φ := φ) (Ico_subset_Icc_self ht') with ⟨l1, -⟩ | ⟨-,
      l2⟩ | ⟨l1, -⟩
    · linarith
    · rw [k2, l2] at h
      -- the ends of the cap curve are different
      have hne : capJ G a θ 1 ≠ capJ G a θ 0 := by
        rw [D.cap0, D.cap1]
        exact fun h => D.exφ (G.β_inj 1 (mem_closedBall_zero_iff.2 (norm_ex φ).le) (by simp) h)
      have hi := capJ_inj G D.lt D.lt'
      have hend : ∀ s ∈ Ioc (0 : ℝ) 1, capJ G a θ s = capJ G a θ 1 → s = 1 := fun s hs h => by
        rcases D.cap_basin ⟨hs.1.le, hs.2⟩ (norm_ex φ).le (h.trans D.cap1) with ⟨h, -⟩ | ⟨h, -⟩
        · linarith [hs.1]
        · exact h
      have hs : (5 * t - 1) / 3 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hs' : (5 * t' - 1) / 3 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases eq_or_lt_of_le hs.2 with e1 | e1
      · rw [e1] at h; have := hend _ hs' h.symm; linarith
      rcases eq_or_lt_of_le hs'.2 with e2 | e2
      · rw [e2] at h; have := hend _ hs h; linarith
      have := hi ⟨hs.1.le, e1⟩ ⟨hs'.1.le, e2⟩ h
      linarith
    · linarith
  · linarith

/-- points of positive height off the cap curve are off the loop -/
lemma off_pt {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ico a (a + 1))
    (h : ¬(s ≤ 1 ∧ x ∈ Icc a θ ∧ (x = a ∨ x = θ ∨ s = 1))) :
    ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ pt G s x := fun t ht he =>
  by
  have h1 : 1 < ‖exp (s + 2 * π * x * I : ℂ)‖ :=
    by rw [Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 hs
  rcases cases (G := G) (a := a) (θ := θ) (φ := φ) ht with ⟨k1, k2⟩ | ⟨⟨k1, k1'⟩, k2⟩ |
      ⟨k1, k2⟩ <;>
    rw [k2] at he
  · exact (G.ψ_out _ h1).2 1 _ (by rw [bt_norm (by linarith [ht.1])]; linarith) he.symm
  · exact capJ_off G D.lt D.lt' hs hx h _ ⟨by linarith, by linarith⟩ he
  · exact (G.ψ_out _ h1).2 1 _ (by rw [bt_norm (by linarith [ht.2])]; linarith) he.symm

/-- points of the basin of angle different from `0` and `φ` are off the loop -/
lemma off_bt {r x : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxφ : x ≠ φ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ bt G r x := fun t ht he =>
  by
  have key :
    ∀ (r' x' : ℝ),
      0 ≤ r' → x' ∈ Ico (0 : ℝ) (0 + 1) → (r : ℂ) * ex x = r' * ex x' → x = x' :=
    fun r' x' h1 hx' h2 => by
    have h3 := congrArg norm h2
    rw [bt_norm hr.le, bt_norm h1] at h3
    subst h3
    exact
      ex_inj (a := 0) ⟨hx.1.le, by linarith [hx.2]⟩ hx'
        (mul_left_cancel₀ (by exact_mod_cast hr.ne') h2)
  rcases D.on_basin ht (by rw [bt_norm hr.le]; exact hr1) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hx.1.ne' (key _ _ (by linarith [ht.1]) (by simp) h2)
  · exact hxφ (key _ _ (by linarith [ht.2]) ⟨D.φ0.le, by linarith [D.φ1]⟩ h2)

lemma off_high {z : ℂ} (hz : Real.exp 1 < ‖z‖) : ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ G.ψ z := by
  have he := Real.exp_pos 1
  obtain ⟨x, h1, h2⟩ := exists_pt (norm_pos_iff.1 (he.trans hz)) a
  have h3 : 1 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt (he.trans hz)).2 hz
  have := D.off_pt (s := Real.log ‖z‖) (by linarith) h1 fun h => by linarith [h.1]
  rwa [pt, h2] at this

/--
the winding number is `1` about the points on the left of the internal ray, if a ray of angle in
`(a, θ)` lands there
-/
lemma wind_left {θ' φ' : ℝ} (hθ' : θ' ∈ Ioo a θ) (hφ' : φ' ∈ Ioo φ 1)
    (hl : G.ψ (ex θ') = G.β 1 (ex φ')) {r x : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo φ 1) : wind (ordJ G a θ φ) (bt G r x) = 1 :=
  by
  have hφ0 := D.φ0
  have hll := D.lt
  obtain ⟨η, hη, h1⟩ :=
    cap_cross G D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) D.inj
      (fun z hz => D.off_high hz) D.lt (κ := 5 / 3) (by norm_num) fun t ht h =>
      by
      have h2 := abs_le.1 h
      rcases cases (G := G) (a := a) (θ := θ) (φ := φ) ht with ⟨h3, -⟩ | ⟨-, h4⟩ | ⟨h3, -⟩
      · linarith [h2.1]
      · rw [h4]; congr 1; ring
      · linarith [h2.2]
          -- the strip
  have c1 :
    IsPreconnected ((fun x : ℝ × ℝ => pt G x.1 x.2) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo a θ)) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
      ((pt_cont G).mono fun x hx => hx.1.1.le)
  have o1 :
    ∀ q ∈ (fun x : ℝ × ℝ => pt G x.1 x.2) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo a θ),
      ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ q :=
    by
    rintro _ ⟨x, hx, rfl⟩
    refine D.off_pt hx.1.1 (mem_ico' D.lt' (Ioo_subset_Icc_self hx.2)) fun h => ?_
    rcases h.2.2 with h | h | h
    · linarith [hx.2.1]
    · linarith [hx.2.2]
    · linarith [hx.1.2]
  have e1 :=
    wind_const D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) c1 o1 (x :=
      pt G (1 - η) ((a + θ) / 2)) (y := pt G (1 / 2) θ')
      ⟨(1 - η, (a + θ) / 2),
        ⟨⟨by simp only []; linarith [hη.2], by simp only []; linarith [hη.1]⟩, by
          simp only []; linarith, by simp only []; linarith⟩,
        rfl⟩
      ⟨(1 / 2, θ'), ⟨⟨by norm_num, by norm_num⟩, hθ'⟩, rfl⟩
        -- the ray of angle `θ'`
  have hland : pt G 0 θ' = bt G 1 φ' := by rw [pt_zero, hl, bt, ofReal_one, one_mul]
  have c2 : IsPreconnected ((fun s : ℝ => pt G s θ') '' Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image _
      ((pt_cont G).comp (f := fun s : ℝ => (s, θ')) (by fun_prop) fun s hs =>
        show 0 ≤ s from hs.1)
  have o2 :
    ∀ q ∈ (fun s : ℝ => pt G s θ') '' Ico (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ q :=
    by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp only []; rw [← h, hland];
      exact D.off_bt one_pos le_rfl ⟨by linarith [hφ'.1], hφ'.2⟩ hφ'.1.ne'
    · exact o1 _ ⟨(s, θ'), ⟨⟨h, hs.2⟩, hθ'⟩, rfl⟩
  have e2 :=
    wind_const D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) c2 o2 (x :=
      pt G (1 / 2) θ') (y := pt G 0 θ') ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      ⟨0, ⟨le_rfl, one_pos⟩, rfl⟩
        -- the basin
  have c3 :
    IsPreconnected ((fun x : ℝ × ℝ => bt G x.1 x.2) '' (Ioc (0 : ℝ) 1 ×ˢ Ioo φ 1)) :=
    by
    refine ((convex_Ioc _ _).prod (convex_Ioo _ _)).isPreconnected.image _ ?_
    exact
      (G.β_cont 1).comp (f := fun x : ℝ × ℝ => (x.1 * ex x.2 : ℂ))
        ((continuous_ofReal.comp continuous_fst).mul
            (ex_cont.comp continuous_snd)).continuousOn
        fun x hx => mem_closedBall_zero_iff.2 (by rw [bt_norm hx.1.1.le]; exact hx.1.2)
  have o3 :
    ∀ q ∈ (fun x : ℝ × ℝ => bt G x.1 x.2) '' (Ioc (0 : ℝ) 1 ×ˢ Ioo φ 1),
      ∀ t ∈ Icc (0 : ℝ) 1, ordJ G a θ φ t ≠ q :=
    by
    rintro _ ⟨x, hx, rfl⟩
    exact D.off_bt hx.1.1 hx.1.2 ⟨by linarith [hx.2.1], hx.2.2⟩ hx.2.1.ne'
  have e3 :=
    wind_const D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) c3 o3 (x := bt G 1 φ')
      (y := bt G r x) ⟨(1, φ'), ⟨⟨one_pos, le_rfl⟩, hφ'⟩, rfl⟩ ⟨(r, x), ⟨hr, hx⟩, rfl⟩
  rw [← e3, ← hland, ← e2, ← e1, h1]

/-- **the crossing of the internal ray**: the winding number would be `2` on the other side
-/
theorem no_left (hJI : JordanIndex) {θ' φ' : ℝ} (hθ' : θ' ∈ Ioo a θ) (hφ' : φ' ∈ Ioo φ 1)
    (hl : G.ψ (ex θ') = G.β 1 (ex φ')) : False :=
  by
  have hφ0 := D.φ0; have hφ1 := D.φ1
  have hp := Real.pi_gt_three
  set u : ℂ → ℂ := fun ζ => 1 / 2 * ex φ * exp (I * ζ) with hu
  have hexp : Real.exp (1 / 2) < 2 :=
    by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hun : ∀ ζ ∈ ball (0 : ℂ) (1 / 2), u ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ =>
    by
    have h1 := (abs_lt.1 ((abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))).1
    rw [mem_ball_zero_iff]
    simp only [hu]
    rw [norm_mul, norm_mul, norm_ex, norm_exp]
    have h2 : (I * ζ).re = -ζ.im := by simp
    have h3 : Real.exp (-ζ.im) < Real.exp (1 / 2) := Real.exp_lt_exp.2 (by linarith)
    rw [h2]; norm_num; linarith
  have h4e : Real.exp (1 / 4) < 2 := lt_trans (Real.exp_lt_exp.2 (by norm_num)) hexp
  have h4e' : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h4e'' : 1 < Real.exp (1 / 4) := Real.one_lt_exp_iff.2 (by norm_num)
  have h4p := Real.exp_pos (-(1 / 4))
  have hpos :
    ∀ t ∈ Icc (1 - Real.exp (1 / 4) / 10) (1 - Real.exp (-(1 / 4)) / 10),
      0 < 10 * (1 - t) :=
    fun t ht => by linarith [ht.2]
  have hJu :
    ∀ t ∈ Icc (1 - Real.exp (1 / 4) / 10) (1 - Real.exp (-(1 / 4)) / 10),
      ordJ G a θ φ t = G.β 1 (u ((-Real.log (10 * (1 - t)) : ℝ) * I)) :=
    fun t ht => by
    have h1 := hpos t ht
    rcases
      cases (G := G) (a := a) (θ := θ) (φ := φ) (t := t)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ with
      ⟨h, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨-, h⟩
    · linarith [ht.1]
    · linarith [ht.1]
    · rw [h, bt]; congr 1; simp only [hu]
      have h2 :
        exp (I * (((-Real.log (10 * (1 - t)) : ℝ) : ℂ) * I)) = ((10 * (1 - t) : ℝ) : ℂ) :=
        by
        rw [show
            I * (((-Real.log (10 * (1 - t)) : ℝ) : ℂ) * I) =
              ((Real.log (10 * (1 - t)) : ℝ) : ℂ)
            by push_cast; linear_combination (-(Real.log (10 * (1 - t)) : ℂ)) * I_sq,
          ← ofReal_exp, Real.exp_log h1]
      rw [h2]; push_cast; ring
  have hj :=
    jump D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) (Q := fun ζ => G.β 1 (u ζ))
      (δ := 1 / 4) (δ' := 1 / 2) (by norm_num) (by norm_num)
      ((G.β_diff 1).comp (by fun_prop) hun)
      (fun ζ hζ ζ' hζ' h =>
        by
        have h1 :=
          G.β_inj 1 (ball_subset_closedBall (hun ζ hζ))
            (ball_subset_closedBall (hun ζ' hζ')) h
        simp only [hu] at h1
        obtain ⟨n, hn⟩ :=
          exp_eq_exp_iff_exists_int.1
            (mul_left_cancel₀ (mul_ne_zero (by norm_num) (exp_ne_zero _)) h1)
        have h2 : ζ = ζ' + n * (2 * π) := mul_left_cancel₀ I_ne_zero (by rw [hn]; ring)
        have h3 := congrArg re h2
        simp at h3
        have h4 := abs_lt.1 ((abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ))
        have h5 := abs_lt.1 ((abs_re_le_norm ζ').trans_lt (mem_ball_zero_iff.1 hζ'))
        have a1 : (-1 : ℝ) < n := by by_contra! hc; nlinarith
        have a2 : (n : ℝ) < 1 := by by_contra! hc; nlinarith
        have b1 : -1 < n := by exact_mod_cast a1
        have b2 : n < 1 := by exact_mod_cast a2
        obtain rfl : n = 0 := by omega
        simpa using h2)
      (t₁ := 1 - Real.exp (1 / 4) / 10) (t₂ := 1 - Real.exp (-(1 / 4)) / 10) (by linarith)
      (by linarith) (by linarith) (y := fun t => -Real.log (10 * (1 - t)))
      (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht => (hpos t ht).ne'))
      (by
        rw [show 10 * (1 - (1 - Real.exp (1 / 4) / 10)) = Real.exp (1 / 4) by ring,
          Real.log_exp])
      (by
        rw [show 10 * (1 - (1 - Real.exp (-(1 / 4)) / 10)) = Real.exp (-(1 / 4)) by ring,
          Real.log_exp, neg_neg])
      (fun t ht => by
        rw [abs_neg, abs_le]
        constructor
        · rw [Real.le_log_iff_exp_le (hpos t ht)]; linarith [ht.2]
        · rw [Real.log_le_iff_le_exp (hpos t ht)]; linarith [ht.1])
      hJu
      (fun t ht hto h =>
        hto
          (by
            have h0 : u 0 = ((1 / 2 : ℝ) : ℂ) * ex φ := by
              simp only [hu, mul_zero, exp_zero, mul_one]; push_cast; ring
            rw [h0] at h
            rcases D.on_basin ht (by rw [bt_norm (by norm_num)]; norm_num) h with ⟨h1, h2⟩ |
              ⟨h1, h2⟩
            · have h3 := congrArg norm h2
              rw [bt_norm (by norm_num), bt_norm (by linarith [ht.1])] at h3
              rw [← h3] at h2
              exact absurd ((mul_left_cancel₀ (by norm_num) h2).trans ex_zero) D.exφ
            · have h3 := congrArg norm h2
              rw [bt_norm (by norm_num), bt_norm (by linarith [ht.2])] at h3
              rw [show t = 9 / 10 by linarith]
              constructor <;> linarith))
  set η₀ := min 1 (min (2 * π * φ) (2 * π * (1 - φ))) with hη₀
  have hη₀0 : 0 < η₀ :=
    lt_min one_pos (lt_min (by positivity) (mul_pos (by positivity) (by linarith)))
  obtain ⟨η, ⟨-, h7⟩, h8, h9⟩ := (hj.and (Ioo_mem_nhdsGT hη₀0)).exists
  have h9' : η < 2 * π * (1 - φ) :=
    h9.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h9'' : η < 2 * π * φ := h9.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2p : 0 < 2 * π := by linarith
  have e1 : ∀ y : ℝ, u y = ((1 / 2 : ℝ) : ℂ) * ex (φ + y / (2 * π)) := fun y =>
    by
    have h1 : ((2 * π : ℝ) : ℂ) * ((y / (2 * π) : ℝ) : ℂ) = y :=
      by rw [← ofReal_mul]; congr 1; field_simp
    simp only [hu]
    rw [ex_add]
    have h2 : ex (y / (2 * π)) = exp (I * y) := by
      rw [ex]; congr 1; rw [← h1]; push_cast
      ring
    rw [h2]; push_cast; ring
  have hq : 0 < η / (2 * π) := by positivity
  have k1 :=
    D.wind_left hθ' hφ' hl (r := 1 / 2) (x := φ + η / (2 * π)) ⟨by norm_num, by norm_num⟩
      ⟨by linarith,
        by
        have : η / (2 * π) < 1 - φ := by rw [div_lt_iff₀ h2p]; linarith
        linarith⟩
  have k2 : G.β 1 (u (η : ℂ)) = bt G (1 / 2) (φ + η / (2 * π)) := by rw [e1]; rfl
  have k3 : G.β 1 (u (-(η : ℂ))) = bt G (1 / 2) (φ + -η / (2 * π)) := by
    have := e1 (-η)
    rw [ofReal_neg] at this; rw [this]; rfl
  rw [k2, k1, k3] at h7
  have k4 : wind (ordJ G a θ φ) (bt G (1 / 2) (φ + -η / (2 * π))) = 2 := by
    linear_combination h7
  have h10 : η / (2 * π) < φ := by rw [div_lt_iff₀ h2p]; linarith
  obtain ⟨e, he, hval⟩ := hJI _ D.cont (closed (G := G) (a := a) (θ := θ) (φ := φ)) D.inj
  have :=
    hval _
      (D.off_bt (r := 1 / 2) (x := φ + -η / (2 * π)) (by norm_num) (by norm_num)
        ⟨by rw [neg_div]; linarith, by rw [neg_div]; linarith⟩ (by rw [neg_div]; linarith))
  rw [k4] at this
  rcases this with h | h
  · norm_num at h
  · rcases he with rfl | rfl <;> norm_num at h

end OrdD

end Ord

/-- **`order`** -/
theorem order_of (hJI : JordanIndex) {C p : ℝ} (G : Rays C p) {a b : ℝ} (hc : G.Cons 1 a b)
    {φ φ' θ θ' : ℝ} (h0 : 0 < φ) (h1 : φ < φ') (h2 : φ' < 1) (hθ : θ ∈ Ioo a b)
    (hθ' : θ' ∈ Ioo a b) (hl : G.ψ (ex θ) = G.β 1 (ex φ))
    (hl' : G.ψ (ex θ') = G.β 1 (ex φ')) : θ < θ' :=
  by
  by_contra! h
  rcases eq_or_lt_of_le h with h3 | h3
  · rw [h3, hl] at hl'
    have h4 :=
      G.β_inj 1 (mem_closedBall_zero_iff.2 (norm_ex φ).le)
        (mem_closedBall_zero_iff.2 (norm_ex φ').le) hl'
    exact h1.ne (ex_inj (a := 0) ⟨h0.le, by linarith⟩ ⟨by linarith, by linarith⟩ h4)
  · exact
      OrdD.no_left (G := G) (a := a) (θ := θ) (φ := φ)
        ⟨hθ.1, by linarith [hθ.2, hc.lt'], h0, by linarith, hc.land_a, hl⟩ hJI ⟨hθ'.1, h3⟩
        ⟨h1, h2⟩ hl'

/--
The part of `Rays.Portrait` that is not plane topology: the vertices, arms and rays of [Jas26b,
Lemma 5.2]. All fields are NEW.
-/
structure PortraitNew {C p : ℝ} (G : Rays C p) : Prop where
  /--
  NEW, [Jas26b, Lemma 5.2(a)] (from [Mil00b]): the vertex of `D_v` is the only vertex on `∂D_v` …
  -/
  vertex_only : ∀ i v, ∀ b : ℂ, ‖b‖ ≤ 1 → G.β i b = G.β v 1 → b = 1
  /-- NEW, [Jas26b, Lemma 5.2(a)]: … at least two rays land at each vertex … -/
  two : ∀ v θ, G.ψ (ex θ) = G.β v 1 → ∃ θ' ∈ Ioo θ (θ + 1), G.ψ (ex θ') = G.β v 1
  /--
  NEW, [Jas26b, Lemma 5.2(a)]: … and the arms and the rays alternate: each sector at a vertex
  contains exactly one of the arms there.
  -/
  arm_sec :
    ∀ v a b,
      G.Cons v a b →
        (∃ i, G.β i 1 = G.β v 1 ∧ G.w i ∈ G.Sec a b) ∧
          ∀ i j,
            G.β i 1 = G.β v 1 →
              G.β j 1 = G.β v 1 → G.w i ∈ G.Sec a b → G.w j ∈ G.Sec a b → G.w i = G.w j
  /--
  NEW, [Jas26b, Lemma 5.2] (the vertices form a cycle; from the internal coordinates, Lemma
  5.1(a)): `f` maps the vertex of `D_i` to that of
    `D_{i+1}` -/
  β_f : ∀ i, f G.c (G.β i 1) = G.β (i + 1) 1
  /--
  NEW, [Jas26b, Lemma 5.2(b)] (from [Mil00b, Lemma 2.7 and Theorem 1.1]): `F` fixes the rays at
  the vertices
  -/
  fix : ∀ v θ, G.ψ (ex θ) = G.β v 1 → ∃ m : ℤ, (2 ^ G.n - 1) * θ = m

/--
**The plane topology in `Rays.Portrait`** (`sec_ray`, `sec_log`, `order`) follows from the
textbook theorems.
-/
theorem portrait_of (hJR : JordanRiemann) (hJI : JordanIndex) {C p : ℝ} {G : Rays C p}
    (hN : PortraitNew G) : G.Portrait
    where
  sec_ray _ _ _ hc _ _ hs h := (Two.of_cons G hc).sec_ray hs h
  sec_log _ _ _ hc _ hq := (Two.of_cons G hc).sec_log hJR hq
  order _ _ hc _ _ _ _ _ h0 h1 h2 hθ hθ' hl hl' := order_of hJI G hc h0 h1 h2 hθ hθ' hl hl'
  vertex_only := hN.vertex_only
  two := hN.two
  arm_sec := hN.arm_sec
  β_f := hN.β_f
  fix := hN.fix

/--
**The first claim of [Jas26b, Lemma 11.4]**: `P₀` is a Jordan domain, bounded by the arcs of the
two rays up to height `1` and the cap.
-/
theorem exists_isCap (hJR : JordanRiemann) {C p : ℝ} {G : Rays C p} (hP : G.Portrait)
    {a b : ℝ} (hc : G.Cons 1 a b) (hw : G.w 1 ∈ G.Sec a b) : ∃ g, G.IsCap a b g :=
  by
  have hw' : G.w 1 ∈ G.P₀ a b :=
    by
    have h := (Rays.lemma_11_4 hP hc hw).2.symm.subset (mem_singleton _)
    exact h.2
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_cap (Two.of_cons G hc) hJR hw'
  exact ⟨g, g1, g2, g3, g4, g5, g6⟩

/--
**[Jas26b, Proposition 11.6]**, from the textbook theorems and the NEW inputs of the earlier
sections (`Rays.Input`, `PortraitNew`, the fields of `Dyn`
and `Rays` marked so) alone: `Rays.prop_11_6` without the hypotheses `OuterBoundary` and
`Rays.IsCap` and without the plane topology in
`Rays.Portrait`. -/
theorem prop_11_6 (hU : Uniformization) (hJI : JordanIndex) (hJR : JordanRiemann) {C : ℝ}
    (hC : 1 ≤ C) :
    ∃ C' ps : ℝ,
      1 ≤ C' ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : Rays C p,
                G.Input →
                  PortraitNew G →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∃ J : ℝ → ℂ,
                            PwSmooth J ∧
                              J 0 = J 1 ∧
                                InjOn J (Ico 0 1) ∧
                                  (∀ t ∈ Icc (0 : ℝ) 1,
                                      J t ∈
                                        (closure (G.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                            ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                              G.Δ i)ᶜ) ∧
                                    (∀ z ∈ closure (G.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊),
                                        wind J z = 1 ∨ wind J z = -1) ∧
                                      (∀ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                          ∀ z ∈ G.Δ i, wind J z = 0) ∧
                                        len
                                            (closure (G.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                  G.Δ i)ᶜ
                                            J ≤
                                          ENNReal.ofReal (LoopLength.Bp p ^ C') :=
  by
  obtain ⟨C', ps, h1, h2, h⟩ := Rays.prop_11_6 hU hJI outerBoundary hC
  refine ⟨C', ps, h1, h2, fun p hp G hI hN a b hc hw => ?_⟩
  have hP := portrait_of hJR hJI hN
  obtain ⟨g, hg⟩ := exists_isCap hJR hP hc hw
  exact h p hp G hI hP a b hc hw g hg

end PartOrd

end MLC.OuterB
