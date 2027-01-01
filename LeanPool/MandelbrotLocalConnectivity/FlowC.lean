/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import LeanPool.MandelbrotLocalConnectivity.FlowB
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Repelling petals, and the flower theorem for a germ

* `par_of_bigO`: the usual form `P(u) - u - a u^(N+1) = O(u^(N+2))` of the hypothesis;
* `Par.inverse`: the local inverse `h` of `P(u) = u + A u^(N+1) + …` is of the same form with `-A`
  in place of `A`;
* **`Par.leau_fatou`**: attracting and repelling petals with holomorphic injective Fatou
  coordinates; together they fill a punctured neighbourhood of `0`;
* `att_enum`: there are exactly `N` attraction vectors.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Flw
open MLC.ParaJ (Zc Par)

variable {P g : ℂ → ℂ} {N : ℕ} {A v u : ℂ} {R : ℝ}

/-- the hypothesis in the form of a Landau symbol -/
theorem par_of_bigO (hN : 0 < N) (hA : A ≠ 0) (hP : AnalyticAt ℂ P 0)
    (hO : (fun u => P u - u - A * u ^ (N + 1)) =O[𝓝 0] fun u => u ^ (N + 2)) :
    ∃ g, Par P g N A :=
  by
  set D : ℂ → ℂ := fun u => P u - u - A * u ^ (N + 1) with hD
  have hDa : AnalyticAt ℂ D 0 :=
    (hP.sub analyticAt_id).sub (analyticAt_const.mul (analyticAt_id.pow _))
  have h1 : ((N + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    by
    by_contra! hlt
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hM] at hlt
    have hM' : M < N + 2 := by exact_mod_cast hlt
    obtain ⟨k, hk, hk0, hkD⟩ := hDa.analyticOrderAt_eq_natCast.1 hM.symm
    obtain ⟨C, hC⟩ := hO.bound
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖k u‖ ≤ C * ‖u‖ ^ (N + 2 - M) :=
      by
      filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds hkD,
        self_mem_nhdsWithin] with u e1 e2 e3
      have hu : 0 < ‖u‖ := norm_pos_iff.2 e3
      have e4 : D u = u ^ M * k u := by simpa using e2
      have e5 : ‖D u‖ ≤ C * ‖u ^ (N + 2)‖ := e1
      rw [e4, norm_mul, norm_pow, norm_pow, show N + 2 = M + (N + 2 - M) by omega,
        pow_add] at e5
      have e6 : ‖u‖ ^ M * ‖k u‖ ≤ ‖u‖ ^ M * (C * ‖u‖ ^ (N + 2 - M)) := by
        rw [mul_left_comm]; exact e5
      exact le_of_mul_le_mul_left e6 (pow_pos hu M)
    have h3 : Tendsto (fun u : ℂ => C * ‖u‖ ^ (N + 2 - M)) (𝓝[≠] 0) (𝓝 0) :=
      by
      have : Continuous fun u : ℂ => C * ‖u‖ ^ (N + 2 - M) := by fun_prop
      have h4 := this.tendsto 0
      rw [norm_zero, zero_pow (by omega), mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h4 :=
      le_of_tendsto_of_tendsto (hk.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
        h3 h2
    exact hk0 (norm_le_zero_iff.1 h4)
  obtain ⟨k, hk, hkD⟩ := (natCast_le_analyticOrderAt hDa).1 h1
  refine
    ⟨fun u => A + u * k u, hN, hA, analyticAt_const.add (analyticAt_id.mul hk), by simp, ?_⟩
  filter_upwards [hkD] with u hu
  have e : P u - u - A * u ^ (N + 1) = u ^ (N + 2) * k u := by simpa [hD] using hu
  linear_combination e

/-- `P` is analytic at `0` -/
lemma Par.analytic (E : Par P g N A) : AnalyticAt ℂ P 0 :=
  (analyticAt_id.add ((analyticAt_id.pow (N + 1)).mul E.an)).congr
    (by filter_upwards [E.eq] with u hu using hu.symm)

/-- **The local inverse.** -/
theorem Par.inverse (E : Par P g N A) : ∃ h k, Par h k N (-A) ∧ (∀ᶠ u in 𝓝 0, h (P u) = u)
    ∧ ∀ᶠ w in 𝓝 0, P (h w) = w := by
  obtain ⟨ρ₁, hρ₁, hi⟩ := Par.inj E
  obtain ⟨ρ₂, hρ₂, ha⟩ := Metric.eventually_nhds_iff_ball.1 (Par.analytic E).eventually_analyticAt
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  set B := ball (0 : ℂ) ρ with hB
  have hBi : InjOn P B := hi.mono (ball_subset_ball (min_le_left _ _))
  have hBd : DifferentiableOn ℂ P B := fun u hu => (ha u (ball_subset_ball (min_le_right _ _)
      hu)).differentiableAt.differentiableWithinAt
  have h0B : (0 : ℂ) ∈ B := mem_ball_self hρ
  have hP0 : P 0 = 0 := E.P0
  set h := invFunOn P B with hh
  have hhd : DifferentiableOn ℂ h (P '' B) := hBd.invFunOn isOpen_ball hBi
  have hPB : IsOpen (P '' B) := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hBd
      hBi
  have h0P : (0 : ℂ) ∈ P '' B := ⟨0, h0B, hP0⟩
  have hl : ∀ u ∈ B, h (P u) = u := fun u hu => hBi.leftInvOn_invFunOn hu
  have hr : ∀ w ∈ P '' B, P (h w) = w := fun w hw => invFunOn_eq hw
  have hh0 : h 0 = 0 := by have := hl 0 h0B; rwa [hP0] at this
  have hha : AnalyticAt ℂ h 0 := hhd.analyticAt (hPB.mem_nhds h0P)
  have hl' : ∀ᶠ u in 𝓝 (0 : ℂ), h (P u) = u :=
    by filter_upwards [isOpen_ball.mem_nhds h0B] with u hu using hl u hu
  have hr' : ∀ᶠ w in 𝓝 (0 : ℂ), P (h w) = w :=
    by filter_upwards [hPB.mem_nhds h0P] with w hw using hr w hw
  -- the derivative of `P` and of `h` at `0`
  have hPd : HasDerivAt P 1 0 := by
    have h1 : HasDerivAt (fun u => u + u ^ (N + 1) * g u) (1 + (((N + 1 : ℕ) : ℂ)
        * 0 ^ N * g 0 + 0 ^ (N + 1) * deriv g 0)) 0 :=
      (hasDerivAt_id (0 : ℂ)).add ((hasDerivAt_pow (N + 1) (0 : ℂ)).mul
          E.an.differentiableAt.hasDerivAt)
    have h2 := h1.congr_of_eventuallyEq (f₁ := P) E.eq
    simpa [E.hN.ne'] using h2
  have hd1 : deriv h 0 = 1 := by
    have h1 : HasDerivAt h (deriv h 0) (P 0) := by rw [hP0]; exact hha.differentiableAt.hasDerivAt
    have h2 := (h1.comp (0 : ℂ) hPd).congr_of_eventuallyEq (f₁ := id)
        (by filter_upwards [hl'] with u hu using hu.symm)
    have := h2.unique (hasDerivAt_id 0); rwa [mul_one] at this
  have hm : AnalyticAt ℂ (dslope h 0) 0 := by obtain ⟨p, hp⟩ := hha; exact ⟨_, hp.dslope_fslope⟩
  have hw : ∀ w, h w = w * dslope h 0 w := fun w => by
    have := sub_smul_dslope h 0 w; rw [sub_zero, hh0, sub_zero, smul_eq_mul] at this; exact
        this.symm
  refine ⟨h, fun w => -(dslope h 0 w) ^ (N + 1) * g (h w), ⟨E.hN, neg_ne_zero.2 E.hA, ?_, ?_, ?_⟩,
      hl', hr'⟩
  · exact (hm.pow _).neg.mul (AnalyticAt.comp_of_eq (g := g) (f := h) E.an hha hh0)
  · show -(dslope h 0 0) ^ (N + 1) * g (h 0) = -A
    rw [dslope_same, hd1, hh0, E.g0]; simp
  · have h1 : Tendsto h (𝓝 0) (𝓝 0) := by have := hha.continuousAt.tendsto; rwa [hh0] at this
    filter_upwards [hr', h1.eventually E.eq] with w e1 e2
    rw [e1] at e2
    have e3 : h w ^ (N + 1) = w ^ (N + 1) * dslope h 0 w ^ (N + 1) := by rw [← mul_pow, ← hw]
    rw [e3] at e2
    linear_combination -e2

/-- **The Leau-Fatou flower theorem** for a germ `P(u) = u + A u^(N+1) + …`: attracting petals
(`Petals`) and repelling petals, the petals of the local inverse, each with an injective
holomorphic Fatou
coordinate. -/
theorem Par.leau_fatou (E : Par P g N A) : ∃ (R : ℝ) (φ : ℂ → ℂ → ℂ) (R' : ℝ) (ψ : ℂ → ℂ → ℂ),
    Petals P N A R φ ∧ 0 < R' ∧ ∃ U ∈ 𝓝 (0 : ℂ),
    (∀ u ∈ U, u ≠ 0 → (∃ v, Att N A v ∧ u ∈ Pet N v R) ∨ ∃ v, Att N (-A) v ∧ u ∈ Pet N v R') ∧
    (∀ v, Att N (-A) v → ∀ u ∈ U, P u ∈ Pet N v R' → u ∈ Pet N v R') ∧
    ∀ v, Att N (-A) v → DifferentiableOn ℂ (ψ v) (Pet N v R') ∧ InjOn (ψ v) (Pet N v R')
        ∧ ∀ u ∈ Pet N v R', P u ∈ Pet N v R' → ψ v (P u) = ψ v u + 1 := by
  obtain ⟨h, k, E', h1, -⟩ := Par.inverse E
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨R, φ, F, -⟩ := Par.flower E one_pos
  obtain ⟨R', ψ, F', hs⟩ := Par.flower E' hρ
  have hN := E.hN
  -- the points near `0` have a large coordinate
  obtain ⟨ρ', hρ', h2⟩ : ∃ ρ' > 0, ∀ u : ℂ, ‖u‖ < ρ' → u ≠ 0 → max R R' < ‖Zc N A u‖ := by
    have h3 : Tendsto (fun u : ℂ => N * ‖A‖ * ‖u‖ ^ N) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun u : ℂ => N * ‖A‖ * ‖u‖ ^ N := by fun_prop
        have h4 := this.tendsto 0
        rw [norm_zero, zero_pow hN.ne', mul_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_pos E.NA_pos (pow_pos (norm_pos_iff.2 hu) _)
    have h4 := (tendsto_inv_nhdsGT_zero.comp h3).eventually_gt_atTop (max R R')
    obtain ⟨ρ', hρ', h5⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h4)
    refine ⟨ρ', hρ', fun u hu hu0 => ?_⟩
    rw [ParaJ.Z_norm]; exact h5 u (mem_ball_zero_iff.2 hu) hu0
  refine ⟨R, φ, R', fun v u => -ψ v u, F, F'.R0, ball 0 (min ρ ρ'), ball_mem_nhds _ (lt_min hρ
      hρ'), fun u hu hu0 => ?_, fun v hv u hu hP => ?_, fun v hv => ⟨(F'.hol v hv).neg,
      fun x hx y hy hxy => ?_, fun u hu hP => ?_⟩⟩
  · have h3 := h2 u ((mem_ball_zero_iff.1 hu).trans_le (min_le_right _ _)) hu0
    set Z := Zc N A u with hZ
    have h4 := norm_le_abs_re_add_abs_im Z
    rcases le_total 0 Z.re with h5 | h5
    · left
      rw [abs_of_nonneg h5] at h4
      exact exists_Pet hN E.hA hu0 (show R < Z.re + |Z.im| by linarith [le_max_left R R'])
    · right
      rw [abs_of_nonpos h5] at h4
      have h6 : Zc N (-A) u = -Z := by rw [hZ, Zc, Zc, mul_neg, neg_mul, inv_neg]
      refine exists_Pet hN E'.hA hu0 ?_
      rw [h6]; change R' < (-Z).re + |(-Z).im|
      rw [neg_re, neg_im, abs_neg]; linarith [le_max_right R R']
  · have := F'.maps v hv hP
    rwa [h1 u (ball_subset_ball (min_le_left _ _) hu)] at this
  · exact F'.inj v hv hx hy (neg_injective hxy)
  · have := F'.abel v hv _ hP
    rw [h1 u (hs v hv hu)] at this
    change -ψ v (P u) = -ψ v u + 1
    rw [this]; ring

/-- there are exactly `N` attraction vectors -/
theorem att_enum (hN : 0 < N) (hA : A ≠ 0) :
    ∃ e : Fin N → ℂ, Injective e ∧ ∀ v, Att N A v ↔ ∃ j, e j = v :=
  by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / (N * A)) hN
  have h0 : Att N A v₀ := by rw [Att, hv₀]; field_simp
  have hne := h0.ne hN
  have hζ := isPrimitiveRoot_exp N hN.ne'
  set ζ := exp (2 * Real.pi * I / N)
  refine
    ⟨fun j => v₀ * ζ ^ (j : ℕ), fun i j h =>
      Fin.ext (hζ.pow_inj i.isLt j.isLt (mul_left_cancel₀ hne h)), fun v => ⟨fun hv => ?_, ?_⟩⟩
  · have h1 : (v / v₀) ^ N = 1 :=
      by
      have e1 : N * A * v ^ N = -1 := hv
      have e2 : N * A * v₀ ^ N = -1 := h0
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hne)]
      exact mul_left_cancel₀ (mul_ne_zero hNc hA) (e1.trans e2.symm)
    have := NeZero.mk hN.ne'
    obtain ⟨i, hi, h2⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨⟨i, hi⟩, by change v₀ * ζ ^ i = v; rw [h2]; field_simp⟩
  · rintro ⟨j, rfl⟩
    have e2 : N * A * v₀ ^ N = -1 := h0
    change N * A * (v₀ * ζ ^ (j : ℕ)) ^ N = -1
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hζ.pow_eq_one, one_pow, mul_one, e2]

end MLC.Flw
