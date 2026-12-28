/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LoopNil
public import LeanPool.MandelbrotLocalConnectivity.StrH

/-! # Continuity of straightening II

A uniform dilatation bound for quadratic-like maps with a fixed ring.

Paper proof: `notes-review/TunCont-proof.md`, section 2. In the coordinate of the target a
quadratic-like map is `p w ↦ w²`, `p` holomorphic and injective on `|w| < R`, `R > 1`, with `|p| ≤
ρ < 1` (`Pair`).
`e1`: for each `ρ` there is ONE `K` such that all these maps with a critical point that does not
escape are conjugate to quadratic polynomials by `K`-quasiconformal homeomorphisms of the plane,
conformal almost everywhere on the filled Julia set.
The proofs of `Str.extend`, `Str.exists_model`, `Str.Mod.straighten` are repeated here with the
quantifiers in this order (`mot_ext'`, `extend_scale'`, `extend_linear'`, `extend'`,
`exists_model'`, `straighten'`). -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib NoWanderingDomains
open Function (invFunOn)

/-! ## 1. Extension with a uniform constant -/

lemma geo_mono {D : ℂ → ℂ} {K K' : ℝ} (h : IsQCGeometric D K) (hK : K ≤ K') : IsQCGeometric D K' :=
  ⟨h.1.trans hK, h.2.1, fun Q => (h.2.2 Q).trans (by gcongr)⟩

lemma geo_le {D : ℂ → ℂ} {b : BeltramiCoeff} {k : ℝ} (h : IsQCAnalytic D b)
    (hb : b.normInf ≤ k) (hk : k < 1) : IsQCGeometric D ((1 + k) / (1 - k)) :=
  by
  refine geo_mono (geometric h) ?_
  have h0 := b.normInf_nonneg
  rw [BeltramiCoeff.K]
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

/--
a holomorphic motion of a set in `|z| < ρ` extends to a quasiconformal homeomorphism that is the
identity on `|z| ≥ ρ`  (`Str.mot_ext` with the bound)
-/
theorem mot_ext' {D : Set ℂ} {F : ℂ → ℂ → ℂ} {ρ : ℝ} (h0 : ∀ a ∈ D, F 0 a = a)
    (hd : ∀ a ∈ D, DifferentiableOn ℂ (fun s => F s a) (ball 0 1))
    (hi : ∀ s ∈ ball (0 : ℂ) 1, InjOn (F s) D)
    (hb : ∀ s ∈ ball (0 : ℂ) 1, ∀ a ∈ D, ‖F s a‖ < ρ) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) :
    ∃ Ω : ℂ ≃ₜ ℂ,
      (∃ b : BeltramiCoeff, b.normInf ≤ ‖s‖ ∧ IsQCAnalytic Ω b) ∧
        (∀ a ∈ D, Ω a = F s a) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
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
  obtain ⟨b, hbn, hq⟩ := BersR.isQCAnalytic hS h1 h2 hs
  refine
    ⟨(BersR.isHomeomorph hS h1 h2 hs).homeomorph (m s), ⟨b, hbn, hq⟩, fun a ha => ?_,
      fun z hz => ?_⟩
  · exact (h3 s hs a (.inl ha)).trans (ite_eq_right (not_le.2 (hD a ha)))
  · exact (h3 s hs z (.inr hz)).trans (ite_eq_left hz)

/--
step (B): from `t ↦ m (l t)` to `m` (`Str.extend_scale`; the constant does not depend on `m`)
-/
lemma extend_scale' {l R : ℝ} (hl : 0 < l) (hl1 : l < 1) (hR : 1 < R) :
    ∃ K : ℝ,
      ∀ {m : ℂ → ℂ} {ρ : ℝ} (_ : DifferentiableOn ℂ m (ball 0 R)) (_ : InjOn m (ball 0 R))
        (_ : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ),
        ∃ Ω : ℂ ≃ₜ ℂ,
          IsQCGeometric Ω K ∧
            (∀ t : ℂ, ‖t‖ < 1 → Ω (m (l * t)) = m t) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  refine
    ⟨(1 + ‖((Real.log (1 / l) / Real.log (R / l) : ℝ) : ℂ)‖) /
        (1 - ‖((Real.log (1 / l) / Real.log (R / l) : ℝ) : ℂ)‖),
      fun {m ρ} hm hi hb => ?_⟩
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
  obtain ⟨Ω, ⟨b, hbn, hbq⟩, h2, h3⟩ :=
    mot_ext' (D := (fun t => m (l * t)) '' ball 0 1) (F := fun s a => m (exp (s * Λ) * J a))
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
  refine ⟨Ω, geo_le hbq hbn (mem_ball_zero_iff.1 hs), fun t ht => ?_, h3⟩
  rw [h2 _ ⟨t, mem_ball_zero_iff.2 ht, rfl⟩]
  dsimp only
  have h4 : exp (((Real.log (1 / l) / Λ : ℝ) : ℂ) * Λ) = ((1 / l : ℝ) : ℂ) := by
    rw [← ofReal_mul, div_mul_cancel₀ _ hΛ0.ne', ← ofReal_exp, Real.exp_log (by positivity)]
  rw [hJm _ (hlb t ht), h4]
  congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast; field_simp

/--
step (A): from a linear map to `t ↦ m (l t)`, for a small `l` (`Str.extend_linear`; the constants
depend on `ρ₀`, `ρ` only)
-/
lemma extend_linear' {ρ₀ ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ) :
    ∃ l K : ℝ,
      0 < l ∧
        l < 1 ∧
          ∀ {m : ℂ → ℂ} {R : ℝ} (_ : 1 < R)
            (_ : DifferentiableOn ℂ m (ball 0 R)) (_ : InjOn m (ball 0 R))
            (_ : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ) (_ : ‖m 0‖ ≤ ρ₀),
            ∃ (Ω : ℂ ≃ₜ ℂ) (c : ℂ),
              c ≠ 0 ∧
                ‖c‖ ≤ ρ ∧
                  IsQCGeometric Ω K ∧
                    (∀ t : ℂ, ‖t‖ < 1 → Ω (c * t) = m (l * t)) ∧
                      ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  refine
    ⟨min (1 / 2) ((ρ - ρ₀) / (4 * (2 * ρ + 1))),
      (1 + (1 + (ρ - ρ₀) / (4 * ρ))⁻¹) / (1 - (1 + (ρ - ρ₀) / (4 * ρ))⁻¹),
      lt_min (by norm_num) (div_pos (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by norm_num), fun {m R} hR hm hi hb hb0 => ?_⟩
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
  have hbR : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hKk : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖k w‖ ≤ 2 * ρ := fun w hw =>
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
        ((hkd.mono hbR).diffContOnCl_ball subset_rfl) (fun z hz => ?_)
        (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff])
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have h1 := congrArg norm (hkm z)
    rw [norm_mul, hz, one_mul] at h1
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    linarith [hb z (hbR (mem_closedBall_zero_iff.2 hz.le)),
      hb 0 (mem_ball_self (by linarith))]
  have hm0 : ‖m 0‖ < ρ := hb 0 (mem_ball_self (by linarith))
  set K₀ := 2 * ρ with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set δ := (ρ - ρ₀) / (4 * ρ) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; linarith [norm_nonneg (m 0)]
  have hδm : δ * ρ = (ρ - ρ₀) / 4 := by rw [hδ]; field_simp
  set l := min (1 / 2) ((ρ - ρ₀) / (4 * (K₀ + 1))) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hl2 : l ≤ 1 / 2 := min_le_left _ _
  have hlK : l * (K₀ + 1) ≤ (ρ - ρ₀) / 4 :=
    by
    have h1 : l ≤ (ρ - ρ₀) / (4 * (K₀ + 1)) := min_le_right _ _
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
  obtain ⟨Ω, ⟨b, hbn, hbq⟩, h2, h3⟩ :=
    mot_ext' (D := (fun t => c * t) '' ball 0 1) (F := fun s a => n s (a / c)) (ρ := ρ)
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
  refine
    ⟨Ω, c, hc0, ?_, by
      have := geo_le hbq hbn (mem_ball_zero_iff.1 hs1)
      rwa [norm_inv, hdn] at this, fun t ht => ?_, h3⟩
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

/--
**extension to a quasiconformal homeomorphism of the plane** (`Str.extend`; the constant depends
on `ρ₀`, `ρ`, `R` only)
-/
theorem extend' {ρ₀ ρ R : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ) (hR : 1 < R) :
    ∃ K : ℝ,
      ∀ {m : ℂ → ℂ} (_ : DifferentiableOn ℂ m (ball 0 R)) (_ : InjOn m (ball 0 R))
        (_ : ∀ t ∈ ball (0 : ℂ) R, ‖m t‖ < ρ) (_ : ‖m 0‖ ≤ ρ₀),
        ∃ (Ω : ℂ ≃ₜ ℂ) (c : ℂ),
          c ≠ 0 ∧
            ‖c‖ ≤ ρ ∧
              IsQCGeometric Ω K ∧
                (∀ t : ℂ, ‖t‖ < 1 → Ω (c * t) = m t) ∧ ∀ z, ρ ≤ ‖z‖ → Ω z = z :=
  by
  obtain ⟨l, K₁, hl, hl1, H₁⟩ := extend_linear' hρ hρ₀
  obtain ⟨K₂, H₂⟩ := extend_scale' hl hl1 hR
  refine ⟨K₂ * K₁, fun {m} hm hi hb h0 => ?_⟩
  obtain ⟨Ω₁, c, hc, hcρ, q1, a1, a2⟩ := H₁ hR hm hi hb h0
  obtain ⟨Ω₂, q2, b1, b2⟩ := H₂ hm hi hb
  refine ⟨Ω₁.trans Ω₂, c, hc, hcρ, q2.comp q1, fun t ht => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, a1 t ht, b1 t ht]
  · rw [Homeomorph.trans_apply, a2 z hz, b2 z hz]

/-! ## 2. The model map with a uniform constant -/

/-- almost every point is good, with the constant of `L` -/
lemma ae_good' {L : ℂ ≃ₜ ℂ} {A O : Set ℂ} {K : ℝ} (_ : Mod L A O)
    (hLK : IsQCGeometric L K) :
    0 ≤ (K - 1) / (K + 1) ∧
      (K - 1) / (K + 1) < 1 ∧ ∀ᵐ z, Mod.Good L ((K - 1) / (K + 1)) z :=
  by
  have hK := hLK.1
  obtain ⟨b, hbk, hb⟩ := isQCAnalytic_of_isQCGeometric hK hLK
  set k := (K - 1) / (K + 1) with hk
  have hbμ : ∀ᵐ z, ‖b.μ z‖ ≤ k :=
    by
    have h1 : eLpNormEssSup b.μ volume ≠ ⊤ := (b.bound.trans ENNReal.one_lt_top).ne
    filter_upwards [eNorm_ae_le_eLpNormEssSup b.μ volume] with z hz
    refine le_trans ?_ hbk
    rw [BeltramiCoeff.normInf, ← toReal_eNorm]
    exact ENNReal.toReal_mono h1 hz
  refine
    ⟨div_nonneg (by linarith) (by linarith), by rw [hk, div_lt_one (by linarith)]; linarith,
      ?_⟩
  have h0 : ∀ᵐ z : ℂ, z ≠ L.symm 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (L.symm 0))
  filter_upwards [IsQCAnalytic.ae_differentiableAt hb, hb.1.2, hb.2.2, h0, hbμ] with z a1 a2
    a3 a4 a5
  have hL : L z ≠ 0 := fun h => a4 (by rw [← h, L.symm_apply_apply])
  have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * L z) (L z) := by
    simpa using hasDerivAt_pow 2 (L z)
  have h1 : HasFDerivAt (Qm L) _ z :=
    hsq.hasFDerivAt.restrictScalars ℝ |>.comp z a1.hasFDerivAt
  have h2 : ∀ v, fderiv ℝ (Qm L) z v = 2 * L z * fderiv ℝ L z v := fun v =>
    by
    have := comp_left (F := fun w : ℂ => w ^ 2) hsq.differentiableAt a1 v
    rwa [hsq.deriv] at this
  have h3 : HasFDerivAt (Qm L) (wir (2 * L z * dz L z) (2 * L z * dzbar L z)) z :=
    h1.congr_fderiv
      (by rw [← h1.fderiv]; ext v; rw [h2, ← wir_dz L, wir_apply, wir_apply]; ring)
  obtain ⟨h4, h5⟩ := dz_of h3
  have hn : 0 < ‖2 * L z‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hL)
  refine ⟨h1.differentiableAt, ?_, ?_⟩
  · rw [BersR.det_eq, h4, h5, norm_mul _ (dz L z), norm_mul _ (dzbar L z)]
    rw [BersR.det_eq] at a2
    nlinarith [mul_pos (mul_pos hn hn) a2]
  · rw [h4, h5, norm_mul _ (dz L z), norm_mul _ (dzbar L z)]
    have a6 : ‖dzbar L z‖ ≤ k * ‖dz L z‖ :=
      by
      have := congrArg norm a3
      rw [norm_mul] at this
      exact this.le.trans (mul_le_mul_of_nonneg_right a5 (norm_nonneg _))
    nlinarith

/-- straightening of the model map (`TnE.straighten'`, with one more assertion: conformal almost
everywhere on `O`) -/
theorem straightenO {L : ℂ ≃ₜ ℂ} {A O : Set ℂ} {K : ℝ} (S : Mod L A O) (hLK : IsQCGeometric L K)
    : ∃ (h : ℂ ≃ₜ ℂ) (y : ℂ), IsQCGeometric h ((1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)))
    ∧ (∀ᵐ z, DifferentiableAt ℝ h z ∧ 0 < (fderiv ℝ h z).det) ∧ (∀ z, h (Qm L z) = f y (h z))
    ∧ h (L.symm 0) = 0 ∧
    ∀ᵐ z, ((∀ n, (Qm L)^[n] z ∈ A) ∨ z ∈ O) → DifferentiableAt ℂ h z := by
  obtain ⟨k0, k1, hg⟩ := ae_good' S hLK
  set k := (K - 1) / (K + 1) with hk
  have horb : ∀ᵐ z, Mod.Orb L k z := S.ae_orbit hg
  obtain ⟨b, hb, hbk⟩ := exists_beltrami (Mod.mu_meas (L := L)) k0 k1 (by
    filter_upwards [horb] with z hz
    obtain ⟨N, hN⟩ := S.mu_spec hz
    have h1 := S.bound k0 hz N
    rw [hN N le_rfl, norm_mul] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 (dz_ne_zero (hz.diff N).2)))
  obtain ⟨w, hw⟩ := mrmt_exists b
  set W : ℂ ≃ₜ ℂ := hw.1.1.homeomorph w
  have hW : IsQCAnalytic W b := hw
  obtain ⟨H, hH⟩ := mqc_global hW
  obtain ⟨⟨bL, hbL⟩, -⟩ := S.analytic
  obtain ⟨H₁, hH₁⟩ := mqc_global hbL
  have hWg : ∀ᵐ z, DifferentiableAt ℝ W z ∧ 0 < (fderiv ℝ W z).det ∧ dzbar W z = Mod.mu L z * dz W
      z := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hW, hW.1.2, hW.2.2] with z a1 a2 a3
    exact ⟨a1, a2, by rw [a3, hb]⟩
  -- the coefficient is invariant
  have hinv : ∀ᵐ z, dzbar (fun u => W (Qm L u)) z = Mod.mu L z * dz (fun u => W (Qm L u)) z := by
    filter_upwards [horb, S.ae_map hWg] with z hz ⟨a1, a2, a3⟩
    obtain ⟨N, hN⟩ := S.mu_spec hz
    obtain ⟨N', hN'⟩ := S.mu_spec hz.next
    set n := max N N' with hn
    have h1 := hN (n + 1) (by omega)
    have h2 := hN' n (by omega)
    obtain ⟨d1, d2⟩ := hz.next.diff n
    have h3 := prop_of_coeff d2 h2 a3
    have g1 : DifferentiableAt ℝ (Qm L) z := (hz 0).1
    refine coeff_of_prop h1 (c := dz W (Qm L z) / dz (Qm L)^[n] (Qm L z)) fun v => ?_
    rw [Mod.iter_succ, show fderiv ℝ (fun u => W (Qm L u)) z = _ from (a1.hasFDerivAt.comp z
        g1.hasFDerivAt).fderiv, show fderiv ℝ (fun u => (Qm L)^[n] (Qm L u)) z = _ from
        (d1.hasFDerivAt.comp z g1.hasFDerivAt).fderiv]
    exact h3 _
  -- so the conjugate map is entire
  set P : ℂ → ℂ := fun ζ => W (Qm L (W.symm ζ)) with hP
  set v : ℂ ≃ₜ ℂ := W.symm.trans L with hv
  have hv0 : v.symm 0 = W (L.symm 0) := rfl
  have hQc : Continuous (Qm L) := L.continuous.pow 2
  have hPd : ∀ ζ, ζ ≠ v.symm 0 → DifferentiableAt ℂ P ζ := fun ζ hζ => by
    set p := L (W.symm ζ) with hp
    have hp0 : p ≠ 0 := fun h => hζ (by rw [hv0, ← h, hp, L.symm_apply_apply, W.apply_symm_apply])
    obtain ⟨H₂, hH₂⟩ := comp hH (of_hol (HP_open p) (by fun_prop) (HP_inj p)) (mapsTo_univ _ _)
    obtain ⟨H₃, hH₃⟩ := comp hH₂ (mono hH₁ ((HP_open p).preimage L.continuous) (subset_univ _))
        (mapsTo_preimage _ _)
    have h1 := hol_quot hW hH₃ (by rw [hb]; exact hinv.mono fun z h _ => h)
    refine h1.differentiableAt ((W.isOpenMap _ ((HP_open p).preimage L.continuous)).mem_nhds
        ⟨W.symm ζ, mem_HP hp0, W.apply_symm_apply ζ⟩)
  obtain ⟨a, β, ha, hab⟩ := quad_of_fold (P := P) (v := v) (W.continuous.comp (hQc.comp
      W.symm.continuous)) hPd fun ζ ζ' => by
    rw [hP]
    simp only [W.injective.eq_iff, Qm]
    exact sq_eq_sq_iff_eq_or_eq_neg
  -- normalization
  set ζ₀ := v.symm 0 with hζ₀
  obtain ⟨h, hh⟩ : ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = a * (W z - ζ₀) := ⟨(W.trans (Homeomorph.subRight
      ζ₀)).trans (Homeomorph.mulLeft₀ a ha), fun z => rfl⟩
  have hhf : (h : ℂ → ℂ) = fun z => (fun w => a * (w - ζ₀)) (W z) := funext hh
  have hT : ∀ w, HasDerivAt (fun w => a * (w - ζ₀)) a w :=
    fun w => by simpa using ((hasDerivAt_id w).sub_const ζ₀).const_mul a
  refine ⟨h, a * (β - ζ₀), ?_, ?_, fun z => ?_, ?_, ?_⟩
  · rw [show (h : ℂ → ℂ) = affineMap a (-(a * ζ₀)) ∘ W from funext fun z => by
      rw [hh, Function.comp, affineMap_apply]; ring]
    exact isQCGeometric_affine_comp (geo_le hW hbk k1) ha
  · filter_upwards [hWg] with z ⟨a1, a2, _⟩
    obtain ⟨t1, -, t3⟩ := RingD.fderiv_hol (hT (W z))
    have h1 := t1.hasFDerivAt.comp z a1.hasFDerivAt
    rw [hhf]
    refine ⟨h1.differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z => (fun w => a * (w - ζ₀)) (W z)) z = _ from h1.fderiv, det_comp, t3]
    have := norm_pos_iff.2 ha
    positivity
  · have h1 := hab (W z)
    rw [hP] at h1
    simp only [W.symm_apply_apply] at h1
    rw [hh, hh, h1, f]; ring
  · rw [hh, ← hv0, sub_self, mul_zero]
  · filter_upwards [hWg] with z ⟨a1, _, a3⟩ hA
    have h0 : Mod.mu L z = 0 := by
      rcases hA with hA | hA
      · exact S.mu_zero hA
      · exact Tendsto.limUnder_eq (tendsto_const_nhds.congr fun n => by rw [dz_hol (S.holO_iter hA
          n), zero_div])
    rw [h0, zero_mul] at a3
    rw [hhf]
    exact (hT (W z)).differentiableAt.comp z (hol_of_dz a1 a3)

/--
**straightening of the model map** (`Str.Mod.straighten` with a constant that depends on the
constant of `L` only)
-/
theorem straighten' {L : ℂ ≃ₜ ℂ} {A O : Set ℂ} {K : ℝ} (S : Mod L A O)
    (hLK : IsQCGeometric L K) :
    ∃ (h : ℂ ≃ₜ ℂ) (y : ℂ),
      IsQCGeometric h ((1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1))) ∧
        (∀ᵐ z, DifferentiableAt ℝ h z ∧ 0 < (fderiv ℝ h z).det) ∧
          (∀ z, h (Qm L z) = f y (h z)) ∧
            h (L.symm 0) = 0 ∧ ∀ᵐ z, (∀ n, (Qm L)^[n] z ∈ A) → DifferentiableAt ℂ h z :=
  let ⟨h, y, h1, h2, h3, h4, h5⟩ := straightenO S hLK;
  ⟨h, y, h1, h2, h3, h4, h5.mono fun _ h hA => h (.inl hA)⟩


/-! ## 3. Pairs -/

/-- the coordinate form of a quadratic-like map: the map is `p w ↦ w²`, `|w| < 1` -/
structure Pair (p : ℂ → ℂ) (R ρ : ℝ) : Prop where
  one_lt : 1 < R
  lt_one : ρ < 1
  diff : DifferentiableOn ℂ p (ball 0 R)
  inj : InjOn p (ball 0 R)
  bd : ∀ w ∈ ball (0 : ℂ) R, ‖p w‖ ≤ ρ

/-- `w` codes the orbit of `p (w 0)`: the next points are `(w 0)² = p (w 1)`, ... -/
def Kp (p : ℂ → ℂ) : Set ℂ :=
  {x | ∃ w : ℕ → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1 ∧ p (w (i + 1)) = w i ^ 2) ∧ p (w 0) = x}

/-- a conjugacy to `f_y`, a `K`-quasiconformal homeomorphism of the plane -/
structure Cj (p : ℂ → ℂ) (ρ K : ℝ) (h : ℂ ≃ₜ ℂ) (y : ℂ) : Prop where
  qc : IsQCGeometric h K
  zero : h (p 0) = 0
  dyn : ∀ w : ℂ, ‖w‖ ^ 2 < (1 + ρ) / 2 → h (w ^ 2) = f y (h (p w))
  img : h '' Kp p = FJ y

/-- `h` is conformal almost everywhere on the filled Julia set -/
def Hl (p : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) : Prop := ∀ᵐ x, x ∈ Kp p → DifferentiableAt ℂ h x

/-- uniform convergence of the pairs -/
def Cv (q : ℕ → ℂ → ℂ) (p : ℂ → ℂ) (R : ℝ) : Prop := TendstoUniformlyOn q p atTop (ball 0 R)

/-- the critical orbit meets `x` after at least one step -/
def Hit (p : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ (j : ℕ) (w : ℕ → ℂ),
    (∀ i ≤ j, w i ∈ ball (0 : ℂ) 1) ∧
      w 0 = 0 ∧ (∀ i < j, p (w (i + 1)) = w i ^ 2) ∧ w j ^ 2 = x

lemma Cj.mono {p : ℂ → ℂ} {ρ ρ' K : ℝ} {h : ℂ ≃ₜ ℂ} {y : ℂ} (hc : Cj p ρ' K h y)
    (h' : ρ ≤ ρ') : Cj p ρ K h y :=
  ⟨hc.qc, hc.zero, fun w hw => hc.dyn w (by linarith), hc.img⟩

lemma Pair.mono {p : ℂ → ℂ} {ρ ρ' R R' : ℝ} (P : Pair p R ρ) (h : ρ ≤ ρ') (h1 : ρ' < 1)
    (h2 : R' ≤ R) (h3 : 1 < R') : Pair p R' ρ' :=
  ⟨h3, h1, P.diff.mono (ball_subset_ball h2), P.inj.mono (ball_subset_ball h2), fun w hw =>
    (P.bd w (ball_subset_ball h2 hw)).trans h⟩

lemma Pair.nonneg {p : ℂ → ℂ} {R ρ : ℝ} (P : Pair p R ρ) : 0 < ρ :=
  by
  by_contra! h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (one_pos.trans P.one_lt)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact P.one_lt
  exact
    zero_ne_one
      (P.inj h0 h1
        ((norm_le_zero_iff.1 ((P.bd _ h0).trans h)).trans
          (norm_le_zero_iff.1 ((P.bd _ h1).trans h)).symm))

/-- the points of a code are in the disk of radius `√ρ` -/
lemma Pair.code {p : ℂ → ℂ} {R ρ : ℝ} (P : Pair p R ρ) {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (h : p a = b ^ 2) : ‖b‖ ^ 2 ≤ ρ := by
  rw [← norm_pow, ← h]; exact P.bd _ (ball_subset_ball P.one_lt.le ha)

/-- **one dilatation bound for the straightening of all pairs with the same `ρ`** -/
theorem e1 {ρ : ℝ} (hρ1 : ρ < 1) : ∃ K : ℝ, ∀ p R, Pair p R ρ → p 0 ∈ Kp p → ∃ (h : ℂ ≃ₜ ℂ) (y : M),
  Cj p ρ K h y ∧ Hl p h := by
  by_cases hρ0 : 0 < ρ
  swap
  · exact ⟨1, fun p R P => absurd P.nonneg hρ0⟩
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = (1 + ρ) / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ₁ := by linarith
  have r2 : ρ₁ < 1 := by linarith
  have r1 : ρ < ρ₁ := by linarith
  set s := Real.sqrt ((ρ₁ + 1) / 2) with hs
  have hs2 : s ^ 2 = (ρ₁ + 1) / 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s < 1 := by nlinarith
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsn : ∀ t : ℂ, ‖(s : ℂ) * t‖ = s * ‖t‖ := fun t => by rw [norm_mul, norm_real,
    Real.norm_of_nonneg hs0.le]
  obtain ⟨K, hext⟩ := extend' hρ r1 ((one_lt_div hs0).2 hs1)
  refine ⟨(1 + (K - 1) / (K + 1)) / (1 - (K - 1) / (K + 1)), fun p R P h0 => ?_⟩
  have hR := P.one_lt
  have hsm : ∀ t ∈ ball (0 : ℂ) (1 / s), (s : ℂ) * t ∈ ball (0 : ℂ) R := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [hsn]; rw [lt_div_iff₀ hs0] at ht; linarith
  obtain ⟨Ω, c, hc, hcρ, hK, e1, e2⟩ := hext (m := fun t => p (s * t)) (P.diff.comp (by fun_prop)
    hsm)
    (fun a ha b hb e => mul_left_cancel₀ hsc (P.inj (hsm a ha) (hsm b hb) e)) (fun t ht => (P.bd _
      (hsm t ht)).trans_lt r1)
    (by rw [mul_zero]; exact P.bd _ (mem_ball_self (one_pos.trans hR)))
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha : (s : ℂ) / c ≠ 0 := div_ne_zero hsc hc
  set L : ℂ ≃ₜ ℂ := Ω.symm.trans (Homeomorph.mulLeft₀ _ ha) with hL
  have hLz : ∀ z, L z = s / c * Ω.symm z := fun z => rfl
  have hLn : ∀ z, ‖L z‖ = s / ‖c‖ * ‖Ω.symm z‖ := fun z => by rw [hLz, norm_mul, norm_div,
    norm_real, Real.norm_of_nonneg hs0.le]
  have hLK : IsQCGeometric L K := by
    rw [show (L : ℂ → ℂ) = affineMap (s / c) 0 ∘ Ω.symm from funext fun z => by rw [hLz,
      Function.comp, affineMap_apply, add_zero]]
    exact isQCGeometric_affine_comp (symm_geometric hK) ha
  -- `L` is the inverse of `p`
  have hLp : ∀ w : ℂ, ‖w‖ < s → L (p w) = w ∧ Ω.symm (p w) ∈ ball 0 ‖c‖ := fun w hw => by
    have h1 : ‖w / s‖ < 1 := by rw [norm_div, norm_real,
      Real.norm_of_nonneg hs0.le, div_lt_one hs0]; exact hw
    have h2 := e1 _ h1
    rw [mul_div_cancel₀ _ hsc] at h2
    have h3 : Ω.symm (p w) = c * (w / s) := by rw [Homeomorph.symm_apply_eq, h2]
    refine ⟨by rw [hLz, h3]; field_simp, ?_⟩
    rw [h3, mem_ball_zero_iff, norm_mul]; exact mul_lt_of_lt_one_right hcn h1
  set A : Set ℂ := Ω.symm ⁻¹' ball 0 ‖c‖ with hA
  have hAL : ∀ z ∈ A, ‖L z‖ < s ∧ p (L z) = z := fun z hz => by
    have hz' : ‖Ω.symm z‖ < ‖c‖ := mem_ball_zero_iff.1 hz
    have h1 : ‖Ω.symm z / c‖ < 1 := by rw [norm_div, div_lt_one hcn]; exact hz'
    have h3 : L z = s * (Ω.symm z / c) := by rw [hLz]; field_simp
    refine ⟨by rw [h3, hsn]; exact mul_lt_of_lt_one_right hs0 h1, ?_⟩
    rw [h3, ← e1 _ h1, mul_div_cancel₀ _ hc, Ω.apply_symm_apply]
  have hAρ : ∀ z ∈ A, ‖z‖ < ρ₁ := fun z hz => by
    obtain ⟨h1, h2⟩ := hAL z hz
    rw [← h2]; exact (P.bd _ (mem_ball_zero_iff.2 (by linarith))).trans_lt r1
  have hO : ∀ z ∈ {z : ℂ | ρ₁ < ‖z‖}, L z = s / c * z := fun z hz => by
    rw [hLz, show Ω.symm z = z by rw [Homeomorph.symm_apply_eq]; exact (e2 z (le_of_lt hz)).symm]
  have hκ : 1 < s ^ 2 / ρ₁ := by rw [one_lt_div hρ, hs2]; linarith
  have hgrow : ∀ z ∈ {z : ℂ | ρ₁ < ‖z‖}, s ^ 2 / ρ₁ * ‖z‖ ≤ ‖Qm L z‖ := fun z hz => by
    have hz' : ρ₁ < ‖z‖ := hz
    rw [Qm, hO z hz, norm_pow, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hs0.le]
    calc s ^ 2 / ρ₁ * ‖z‖ = s ^ 2 * (ρ₁ * ‖z‖) / ρ₁ ^ 2 := by field_simp
      _ ≤ s ^ 2 * (‖z‖ * ‖z‖) / ‖c‖ ^ 2 := by gcongr
      _ = _ := by field_simp
  have hOO : MapsTo (Qm L) {z : ℂ | ρ₁ < ‖z‖} {z : ℂ | ρ₁ < ‖z‖} := fun z hz => by
    have hz' : ρ₁ < ‖z‖ := hz
    have := hgrow z hz
    change ρ₁ < ‖Qm L z‖; nlinarith
  have hsD : ball (0 : ℂ) s ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hS : Mod L A {z : ℂ | ρ₁ < ‖z‖} := by
    refine ⟨⟨_, hLK⟩, isOpen_ball.preimage Ω.symm.continuous, isOpen_lt continuous_const
      continuous_norm, fun z hz => ?_, ?_, hOO, fun z hz => ?_, fun z hz h => ?_, ?_,
      fun z hz => ?_⟩
    · obtain ⟨h1, h2⟩ := hAL z hz
      have h3 := mem_ball_zero_iff.2 h1
      have h4 := Koebe.deriv_ne_zero_of_injOn isOpen_ball P.diff P.inj (hsD h3)
      refine (HasDerivAt.of_local_left_inverse L.continuous.continuousAt (P.diff.differentiableAt
        (isOpen_ball.mem_nhds (hsD h3))).hasDerivAt h4 ?_).differentiableAt.differentiableWithinAt
      filter_upwards [(isOpen_ball.preimage Ω.symm.continuous).mem_nhds hz] with u hu using (hAL u
        hu).2
    · exact (Differentiable.differentiableOn (f := fun z : ℂ => (s : ℂ) / c * z) (by
      fun_prop)).congr hO
    · have h5 : ‖c‖ ≤ ‖Ω.symm z‖ := not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)
      have h6 : s ≤ ‖L z‖ := by
        rw [hLn]
        calc s = s / ‖c‖ * ‖c‖ := by field_simp
          _ ≤ _ := by gcongr
      change ρ₁ < ‖L z ^ 2‖
      rw [norm_pow]; nlinarith
    · exact absurd h (not_lt.2 (hAρ z hz).le)
    · refine isBounded_iff_forall_norm_le.2 ⟨ρ₁, fun z hz => not_lt.1 hz⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      have h5 : ∀ n : ℕ, (s ^ 2 / ρ₁) ^ n * ‖z‖ ≤ ‖(Qm L)^[n] z‖ := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', pow_succ']
          refine le_trans ?_ (hgrow _ (hOO.iterate n hz))
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity)
      exact tendsto_atTop_mono h5 ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const (hρ.trans
        hz))
  -- the filled Julia set
  have hKA : Kp p = {z | ∀ n, (Qm L)^[n] z ∈ A} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : ∀ i, ‖w i‖ < s := fun i => by
        have := P.code (hw (i + 1)).1 (hw i).2
        nlinarith [norm_nonneg (w i)]
      have h2 : ∀ n, (Qm L)^[n] (p (w 0)) = p (w n) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, Qm, (hLp _ (h1 n)).1, (hw n).2]
      intro n
      rw [h2]; exact (hLp _ (h1 n)).2
    · intro hz
      refine ⟨fun n => L ((Qm L)^[n] z), fun i => ⟨mem_ball_zero_iff.2 ((hAL _ (hz i)).1.trans hs1),
        ?_⟩, (hAL _ (hz 0)).2⟩
      rw [(hAL _ (hz (i + 1))).2, Function.iterate_succ_apply', Qm]
  obtain ⟨h, y, hqc, -, hdyn, hz, hhol⟩ := straighten' hS hLK
  have him := hS.image_K hdyn
  rw [← hKA] at him
  have hz0 : L.symm 0 = p 0 := by rw [Homeomorph.symm_apply_eq]; exact ((hLp 0 (by
    rw [norm_zero]; exact hs0)).1).symm
  rw [hz0] at hz
  have hy : y ∈ M := by
    have h1 := mem_image_of_mem h h0
    rw [him, hz] at h1; exact h1
  refine ⟨h, ⟨y, hy⟩, ⟨hqc, hz, fun w hw => ?_, him⟩, ?_⟩
  · rw [← hdyn, Qm, (hLp w (by nlinarith [norm_nonneg w])).1]
  · rw [Hl, hKA]; exact hhol

end MLC.TnE
