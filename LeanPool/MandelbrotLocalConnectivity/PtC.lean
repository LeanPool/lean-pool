/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtB

/-! # One bush: distances and heights

Package B2 of `notes-review/PartB-blueprint.md`: Euclidean estimates from the rings
(`Funnel.circle_estimate`, `Funnel.log_le_of_circles`).

* `hole_dist`: a point outside the closed collar of height `t` of a hole `K` is `≥ e^{-2π/t} diam
  K / 2` away from `K`;
* `outer_dist`: a point that is not in the outer collar of height `t` is in the disk of radius `1
  / (1 + e^{-2π/t})`, if `0 ∈ 𝒦`;
* `ring_up`: a ring in the disk that winds around two points at distance `δ` has height `≤ 26 π /
  δ`. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

lemma collar_dist {K : Set ℂ} {ρ : ℂ → ℂ} {H : ℝ} (C : Collar K ρ H)
    (hd : DifferentiableOn ℂ ρ (S H)) {t : ℝ} (ht0 : 0 < t) (ht : t < H) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∉ D K ρ t) : 1 / 2 * Real.exp (-(2 * π / t)) * diam K ≤ ‖y - x‖ :=
  by
  have h1 : ModGE (D K ρ t) K (t - 0) := C.modGE hd le_rfl ht.le subset_union_left
  rw [sub_zero] at h1
  exact
    circle_estimate ((C.isCompact_Dc ht0 ht).isBounded.subset D_subset_Dc) subset_union_left
      C.conn.isPreconnected ht0 h1 hx hy

/-- distance from a hole -/
lemma hole_dist {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (A : Height.AnnularCover U 𝒦 K h P)
    {t : ℝ} (ht0 : 0 < t) (ht : t < h / 2) {x y : ℂ} (hx : x ∈ K) (hy : y ∉ D K P t) :
    1 / 2 * Real.exp (-(2 * π / t)) * diam K ≤ ‖y - x‖ :=
  collar_dist A.collar (A.holo.mono (S_mono (by linarith [A.pos]))) ht0 ht hx hy

/-- distance from the unit circle -/
lemma outer_dist {𝒦 : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (B : AF (ball 0 1 \ 𝒦) (outF (ball 0 1)) P h)
    (hi : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n)
    (hk : IsCompact 𝒦) (hks : 𝒦 ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ 𝒦) {t : ℝ} (ht0 : 0 < t)
    (ht : t < h / 2) {y : ℂ} (hy : ‖y‖ < 1) (hyP : y ∉ P '' S t) :
    ‖y‖ ≤ 1 / (1 + Real.exp (-(2 * π / t))) :=
  by
  obtain ⟨Y', C, d1, d2⟩ := outer_AC B hi hk hks h0
  have hh := B.h_pos
  have CC :=
    C.collar (isCompact_closedBall _ _)
      ⟨⟨0, by simp⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩ d1
  set e := Real.exp (-(2 * π / t)) with he
  have e0 : 0 < e := Real.exp_pos _
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [norm_zero]; positivity
  have n0 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have n0' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have h1 :=
    collar_dist CC (C.diff.mono (S_mono (by linarith))) ht0 ht (x := (‖y‖ : ℂ) * y⁻¹) (y :=
      y⁻¹)
      (by
        rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, norm_norm,
          mul_inv_cancel₀ n0.ne'])
      (by
        rintro (h | ⟨z, hz, h⟩)
        · rw [mem_closedBall_zero_iff, norm_inv] at h
          exact absurd h (not_le.2 ((one_lt_inv₀ n0).2 hy))
        · exact hyP ⟨z, hz, inv_injective h⟩)
  rw [Metric.diam_closedBall_eq _ (zero_le_one)] at h1
  have h2 : ‖y⁻¹ - (‖y‖ : ℂ) * y⁻¹‖ = (1 - ‖y‖) / ‖y‖ := by
    rw [show y⁻¹ - (‖y‖ : ℂ) * y⁻¹ = ((1 - ‖y‖ : ℝ) : ℂ) * y⁻¹ by push_cast; ring, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
  rw [h2, le_div_iff₀ n0] at h1
  rw [le_div_iff₀ (by linarith)]; linarith

/-- **[Blueprint, `RingUp`]**, with the curves given by their winding numbers -/
theorem ring_up {A : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hA : DifferentiableOn ℂ A (S m))
    (hAm : MapsTo A (S m) (ball 0 1)) (hAp : ∀ z ∈ S m, A (z + 1) = A z)
    (hAi : InjOn A (Rc m)) {q₁ q₂ : ℂ} (h1 : ‖q₁‖ < 1) (h2 : ‖q₂‖ < 1) (hne : q₁ ≠ q₂)
    (hw : ∀ y ∈ Ioo 0 m, wind (cv A y) q₁ ≠ 0 ∧ wind (cv A y) q₂ ≠ 0) :
    m ≤ 26 * π / ‖q₁ - q₂‖ := by
  set δ := ‖q₁ - q₂‖ with hδ
  have δ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have δ' : (δ : ℂ) ≠ 0 := by exact_mod_cast δ0.ne'
  set u : ℂ := (q₁ - q₂) / δ with hu
  have un : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, norm_norm, div_self δ0.ne']
  have hq : q₁ = q₂ + δ * u := by rw [hu]; field_simp; ring
      -- every ray from an encircled point meets the curve
  have ray :
    ∀ y ∈ Ioo 0 m,
      ∀ q v : ℂ,
        ‖q‖ < 1 →
          ‖v‖ = 1 → wind (cv A y) q ≠ 0 → ∃ s ≥ (0 : ℝ), ∃ t : ℝ, cv A y t = q + s * v :=
    fun y hy q v hq hv hw => by
    by_contra! hno
    have hS : IsPreconnected ((fun s : ℝ => q + s * v) '' Ici 0) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have e1 :=
      wind_const (cv_cont hA.continuousOn hy).continuousOn (cv_loop hAp hy) hS
        (by rintro _ ⟨s, hs, rfl⟩ t _; exact hno s hs t) (x := q) (y := q + (3 : ℝ) * v)
        ⟨0, by simp, by simp⟩ ⟨3, by norm_num, rfl⟩
    refine
      hw
        (e1.trans
          (Annul.wind_far (cv_cont hA.continuousOn hy).continuousOn (cv_loop hAp hy)
            fun t _ => ?_))
    have a1 := mem_ball1.1 (hAm (line_mem hy t))
    have a2 : ‖((3 : ℝ) : ℂ) * v‖ = 3 := by rw [norm_mul, hv, Complex.norm_real]; norm_num
    have a3 : ‖((3 : ℝ) : ℂ) * v‖ ≤ ‖q + ((3 : ℝ) : ℂ) * v‖ + ‖q‖ := by
      have := norm_sub_le (q + ((3 : ℝ) : ℂ) * v) q; rwa [add_sub_cancel_left] at this
    rw [cv]; linarith
  set x : ℂ := -(3 * u) with hx
  have hu2 : u.re * u.re + u.im * u.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, un]
    norm_num
  have sq :
    ∀ s : ℝ,
      ‖q₂ + s * u - x‖ ^ 2 =
        (3 + s) ^ 2 + 2 * (3 + s) * (q₂.re * u.re + q₂.im * u.im) + ‖q₂‖ ^ 2 :=
    fun s =>
    by
    rw [hx, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp
    linear_combination ((3 + s) ^ 2) * hu2
  set a := q₂.re * u.re + q₂.im * u.im with ha
  have a1 : |a| ≤ 1 := by
    have h3 : a = (q₂ * conj u).re := by simp [ha]
    rw [h3]; refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, un, mul_one]; exact h2.le
  obtain ⟨a2, a3⟩ := abs_le.1 a1
  have n2 : 0 ≤ ‖q₂‖ := norm_nonneg _
  have δ2 : δ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  set r₁ := ‖q₂ - x‖ with hr₁
  set r₂ := ‖q₁ - x‖ with hr₂
  have s1 : r₁ ^ 2 = 9 + 6 * a + ‖q₂‖ ^ 2 := by
    have := sq 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    rw [hr₁, this]
    ring
  have s2 : r₂ ^ 2 = (3 + δ) ^ 2 + 2 * (3 + δ) * a + ‖q₂‖ ^ 2 := by
    have := sq δ
    rw [← hq] at this
    rw [hr₂, this]
  have hr1 : 0 < r₁ := by
    have h3 : 0 ≤ r₁ := norm_nonneg _
    rcases h3.eq_or_lt with h4 | h4
    · rw [← h4] at s1
      nlinarith
    · exact h4
  have hr2 : 0 ≤ r₂ := norm_nonneg _
  have hr12 : r₁ ^ 2 + 4 * δ ≤ r₂ ^ 2 := by rw [s1, s2]; nlinarith
  have hlt : r₁ < r₂ := by nlinarith
  have hr2' : r₂ ≤ 5 :=
    by
    have h3 : ‖x‖ = 3 := by rw [hx, norm_neg, norm_mul, un]; norm_num
    have := norm_sub_le q₁ x; linarith
  have key :=
    log_le_of_circles hm hA hAi (x := x) hr1 hlt hAp fun r hr y hy =>
      by
      obtain ⟨s, hs, t, ht⟩ := ray y hy q₁ u h1 un (hw y hy).1
      obtain ⟨s', hs', t', ht'⟩ := ray y hy q₂ (-u) h2 (by rw [norm_neg, un]) (hw y hy).2
      have c1 : r₂ ≤ ‖cv A y t - x‖ :=
        by
        refine (pow_le_pow_iff_left₀ hr2 (norm_nonneg _) two_ne_zero).1 ?_
        rw [ht, hq, show q₂ + δ * u + s * u = q₂ + ((δ + s : ℝ) : ℂ) * u by push_cast; ring,
          sq, s2];
        nlinarith
      by_cases h3 : s' ≤ 4
      · have c2 : ‖cv A y t' - x‖ ≤ r₁ :=
          by
          refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr1.le two_ne_zero).1 ?_
          rw [ht', show q₂ + s' * -u = q₂ + ((-s' : ℝ) : ℂ) * u by push_cast; ring, sq, s1];
          nlinarith
        have hc : ContinuousOn (fun t => ‖cv A y t - x‖) univ :=
          ((cv_cont hA.continuousOn hy).sub continuous_const).norm.continuousOn
        obtain ⟨t₀, -, h4⟩ :=
          isPreconnected_univ.intermediate_value (mem_univ t') (mem_univ t) hc
            (show r ∈ Icc _ _ from ⟨c2.trans hr.1.le, hr.2.le.trans c1⟩)
        exact ⟨t₀ + y * I, by simp, h4⟩
      · exfalso
        have b1 := mem_ball1.1 (hAm (line_mem hy t'))
        rw [show A (t' + y * I) = q₂ + s' * -u from ht'] at b1
        have b2 := norm_sub_le (q₂ + s' * -u) q₂
        rw [add_sub_cancel_left, norm_mul, norm_neg, un, Complex.norm_real,
          Real.norm_of_nonneg hs'] at b2;
        linarith
  have hr20 : 0 < r₂ := hr1.trans hlt
  have l1 : δ / 13 ≤ Real.log (r₂ / r₁) :=
    by
    have h3 := Real.one_sub_inv_le_log_of_pos (x := (r₂ / r₁) ^ 2) (by positivity)
    rw [Real.log_pow] at h3
    have h4 : 2 * (δ / 13) ≤ 1 - ((r₂ / r₁) ^ 2)⁻¹ :=
      by
      rw [div_pow, inv_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
        div_le_iff₀ (by positivity)]
      have h25 : 0 ≤ 25 - r₂ ^ 2 := by nlinarith
      nlinarith [mul_nonneg δ0.le h25]
    push_cast at h3; linarith
  have h5 := l1.trans key
  rw [div_le_div_iff₀ (by norm_num) hm] at h5
  rw [le_div_iff₀ δ0]; linarith

end MLC.Pt
