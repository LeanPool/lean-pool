/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import LeanPool.MandelbrotLocalConnectivity.GaussB
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestC

/-! # The hyperbolic density at a puncture and at `∞`

For `X = ℂ \ E`, `E` finite, and `V = W (log λ_X)`: `(z - e) V(z) → -1` at each `e ∈ E`
(`tendsto_puncture`) and `(z - e₀) V(z) → -1` for `z → ∞` (`tendsto_infty`); the second follows
from the first by the change of variables
`z ↦ 1/(z - e₀)`. Also `1 / (λ_X(z) |z - e|) ≤ C + |log |z - e||` near `e` (`additive`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Gauss
open MLC.Cusp

/-- `W (log λ)` for the complement of `E` -/
noncomputable def V (E : Set ℂ) : ℂ → ℂ := W fun y => Real.log (lam Eᶜ y)

variable {E : Set ℂ} {e : ℂ} {q : ℂ → ℂ}

lemma compl_nontriv (hE : E.Nontrivial) : (Eᶜ)ᶜ.Nontrivial := by rwa [compl_compl]

/-- the facts on `λ` at a point of `ℂ \ E` -/
lemma lam_facts (hU : CoverFacts.PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) {z : ℂ}
    (hz : z ∉ E) :
    0 < lam Eᶜ z ∧
      ContDiffAt ℝ 1 (V E) z ∧
        DifferentiableAt ℝ (fun y => Real.log (lam Eᶜ y)) z ∧
          fderiv ℝ (V E) z 1 + I * fderiv ℝ (V E) z I = ((lam Eᶜ z ^ 2 : ℝ) : ℂ) :=
  by
  have hc := (isPathConnected_compl hE).isConnected
  obtain ⟨P, hP⟩ := hU _ hE.isClosed.isOpen_compl hc (compl_nontriv hEn)
  exact lam_curv hP hE.isClosed.isOpen_compl hc.isPreconnected hz

/-- punctured neighbourhoods in the coordinate of the chart -/
lemma punct_le (h : CuspChart E e q) : 𝓝[≠] e ≤ map q (𝓝[≠] 0) := by
  intro S hS
  rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
  obtain ⟨U, hU, hUS⟩ := hS
  have hs := (h.analyticAt h00).hasStrictDerivAt
  have h1 : q '' U ∈ 𝓝 e := by rw [← h.zero, ← hs.map_nhds_eq h.deriv_ne]; exact image_mem_map hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨_, h1, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
  exact hUS ⟨ht, fun h0 => hne (by rw [mem_singleton_iff.1 h0]; exact h.zero)⟩

lemma ev_disk : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) 1 ∧ t ≠ 0 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht hne using ⟨ht, hne⟩

lemma chart_deriv_ne (h : CuspChart E e q) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    deriv q t ≠ 0 :=
  h.cov.deriv_ne ⟨ht, h0⟩ (h.maps t ht h0)

/-- `V` in the coordinate of the chart -/
lemma V_chart (hU : CoverFacts.PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial)
    (h : CuspChart E e q) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    V E (q t) * deriv q t + deriv (deriv q) t / deriv q t =
      (-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) :=
  by
  have hq := h.analyticAt ht
  have hd := chart_deriv_ne h ht h0
  have hl := (lam_facts hU hE hEn (h.maps t ht h0)).2.2.1
  have hlog : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 ht)
  have hev :
    (fun x => Real.log (lam Eᶜ (q x)) + Real.log ‖deriv q x‖) =ᶠ[𝓝 t] fun x =>
      -Real.log ‖x‖ - Real.log (-Real.log ‖x‖) :=
    by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (show t ∈ ball (0 : ℂ) 1 \ {0} from ⟨ht, h0⟩)] with
      x hx
    have hx0 : x ≠ 0 := hx.2
    have h1 := h.lam_mul hE.isClosed hx.1 hx0
    have h2 : 0 < -Real.log ‖x‖ :=
      neg_pos.2 (Real.log_neg (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx.1))
    rw [←
      Real.log_mul (lam_facts hU hE hEn (h.maps x hx.1 hx0)).1.ne'
        (norm_ne_zero_iff.2 (chart_deriv_ne h hx.1 hx0)),
      h1, one_div, Real.log_inv, Real.log_mul (norm_ne_zero_iff.2 hx0) h2.ne'];
    ring
  have hk :
    HasDerivAt (fun s : ℝ => -s - Real.log (-s)) (-1 - 1 / Real.log ‖t‖) (Real.log ‖t‖) :=
    by
    refine
      ((hasDerivAt_id' _).fun_neg.fun_sub
            ((hasDerivAt_id' _).fun_neg.log (by linarith))).congr_deriv
        ?_
    rw [neg_div_neg_eq]
  have h1 := W_congr hev
  rw [W_real (u := fun x => Real.log ‖x‖) (k := fun s : ℝ => -s - Real.log (-s))
      (diff_log_norm (f := fun x => x) (hasDerivAt_id' t) h0) hk,
    W_log_norm (f := fun x => x) (hasDerivAt_id' t) h0,
    W_add (u := fun x => Real.log (lam Eᶜ (q x))) (v := fun x => Real.log ‖deriv q x‖)
      (hl.comp t (hq.differentiableAt.restrictScalars ℝ))
      (diff_log_norm hq.deriv.differentiableAt.hasDerivAt hd),
    W_comp (u := fun y => Real.log (lam Eᶜ y)) hq.differentiableAt.hasDerivAt hl,
    W_log_norm hq.deriv.differentiableAt.hasDerivAt hd] at h1
  exact h1

lemma slope_tendsto (h : CuspChart E e q) :
    Tendsto (fun t => (q t - e) / t) (𝓝[≠] 0) (𝓝 (deriv q 0)) :=
  by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt
  refine h1.congr fun t => ?_
  rw [slope_def_field, h.zero, sub_zero]

lemma log_tendsto : Tendsto (fun t : ℂ => Real.log ‖t‖) (𝓝[≠] 0) atBot := by
  refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun t : ℂ => ‖t‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) := continuous_norm.tendsto 0
    rw [norm_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using norm_ne_zero_iff.2 ht

/-- **at a puncture** -/
theorem tendsto_puncture (hU : CoverFacts.PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial)
    (he : e ∈ E) : Tendsto (fun z => (z - e) * V E z) (𝓝[≠] e) (𝓝 (-1)) :=
  by
  obtain ⟨q, h⟩ := PlaneRest.cuspChart hU E hE hEn e he
  refine Tendsto.mono_left ?_ (punct_le h)
  rw [tendsto_map'_iff]
  have hd0 := h.deriv_ne
  have a1 := slope_tendsto h
  have a2 : Tendsto (deriv q) (𝓝[≠] 0) (𝓝 (deriv q 0)) :=
    ((h.analyticAt h00).deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have a3 : Tendsto (fun t => deriv (deriv q) t) (𝓝[≠] 0) (𝓝 (deriv (deriv q) 0)) :=
    ((h.analyticAt h00).deriv.deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have a4 : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a5 :
    Tendsto (fun t : ℂ => ((-1 - 1 / Real.log ‖t‖ : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 ((-1 - 0 : ℝ) : ℂ)) :=
    by
    refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub ?_)
    simp only [one_div]; exact tendsto_inv_atBot_zero.comp log_tendsto
  have key := (a1.div a2 hd0).mul (a5.sub (a4.mul (a3.div a2 hd0)))
  rw [div_self hd0] at key
  have e1 : (1 : ℂ) * (((-1 - 0 : ℝ) : ℂ) - 0 * (deriv (deriv q) 0 / deriv q 0)) = -1 := by
    push_cast; ring
  rw [e1] at key
  refine key.congr' ?_
  filter_upwards [ev_disk] with t ht
  have h1 := V_chart hU hE hEn h ht.1 ht.2
  have h2 := chart_deriv_ne h ht.1 ht.2
  have h3 := ht.2
  simp only [Function.comp_apply, Pi.div_apply]
  have h4 :
    V E (q t) =
      ((-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) - deriv (deriv q) t / deriv q t) / deriv q t :=
    by rw [eq_div_iff h2]; linear_combination h1
  rw [h4]
  generalize ((-1 - 1 / Real.log ‖t‖ : ℝ) : ℂ) = c
  field_simp

/-- the density in the coordinate `1/(z - e₀)` -/
lemma lam_inv {E' : Set ℂ} (hE : IsClosed E) (hE' : IsClosed E') {e₀ : ℂ} (h0 : e₀ ∈ E)
    (h0' : (0 : ℂ) ∈ E') (hm : ∀ z, z ≠ e₀ → (z ∈ E ↔ (z - e₀)⁻¹ ∈ E')) {z : ℂ}
    (hz : z ∉ E) : lam Eᶜ z = lam E'ᶜ (z - e₀)⁻¹ * ‖(z - e₀)⁻¹‖ ^ 2 :=
  by
  have hne : ∀ x, x ∉ E → x - e₀ ≠ 0 := fun x hx h => hx (by rw [sub_eq_zero.1 h]; exact h0)
  have hd : ∀ x, x ∉ E → HasDerivAt (fun x => (x - e₀)⁻¹) (-1 / (x - e₀) ^ 2) x :=
    fun x hx => ((hasDerivAt_id' x).sub_const e₀).fun_inv (hne x hx)
  have hd' : ∀ y, y ∉ E' → HasDerivAt (fun y : ℂ => e₀ + y⁻¹) (-(y ^ 2)⁻¹) y := fun y hy =>
    (hasDerivAt_inv (fun h => hy (by rw [h]; exact h0'))).const_add e₀
  have hz' : (z - e₀)⁻¹ ∉ E' := fun h => hz ((hm z fun h => hz (h ▸ h0)).2 h)
  have h1 :=
    lam_comp_le hE.isOpen_compl (Y := E'ᶜ)
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx h => hx ((hm x fun h => hx (h ▸ h0)).2 h)) hz
  have h2 :=
    lam_comp_le hE'.isOpen_compl (Y := Eᶜ) (h := fun y => e₀ + y⁻¹)
      (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt)
      (fun y hy h => by
        have hy0 : y ≠ 0 := fun h => hy (by rw [h]; exact h0')
        have := (hm (e₀ + y⁻¹) (by simpa using hy0)).1 h
        rw [add_sub_cancel_left, inv_inv] at this; exact hy this)
      hz'
  rw [(hd z hz).deriv] at h1
  rw [(hd' _ hz').deriv] at h2
  rw [inv_inv, add_sub_cancel] at h2
  have hp := norm_pos_iff.2 (hne z hz)
  simp only [norm_div, norm_neg, norm_one, norm_inv, norm_pow, inv_pow, inv_inv] at h1 h2 ⊢
  rw [one_div] at h1
  refine le_antisymm ?_ h1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h2

lemma inv_set (hE : E.Finite) (hEn : E.Nontrivial) {e₀ : ℂ} :
    ∃ E' : Set ℂ,
      E'.Finite ∧ E'.Nontrivial ∧ (0 : ℂ) ∈ E' ∧ ∀ z, z ≠ e₀ → (z ∈ E ↔ (z - e₀)⁻¹ ∈ E') :=
  by
  refine
    ⟨insert 0 ((fun z => (z - e₀)⁻¹) '' (E \ { e₀ })), (hE.sdiff.image _).insert 0, ?_,
      mem_insert _ _, fun z hz => ⟨fun h => Or.inr ⟨z, ⟨h, hz⟩, rfl⟩, ?_⟩⟩
  · obtain ⟨x, hx, hne⟩ := hEn.exists_ne e₀
    exact
      ⟨0, mem_insert _ _, (x - e₀)⁻¹, Or.inr ⟨x, ⟨hx, hne⟩, rfl⟩,
        (inv_ne_zero (sub_ne_zero.2 hne)).symm⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 hz))
    · rw [← sub_left_inj.1 (inv_injective h)]; exact hx.1

/-- **at infinity** -/
theorem tendsto_infty (hU : CoverFacts.PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial)
    {e₀ : ℂ} (h0 : e₀ ∈ E) :
    Tendsto (fun z => (z - e₀) * V E z) (Bornology.cobounded ℂ) (𝓝 (-1)) :=
  by
  obtain ⟨E', hf, hn, h0', hm⟩ := inv_set hE hEn (e₀ := e₀)
  have h1 := tendsto_puncture hU hf hn h0'
  have h2 : Tendsto (fun z : ℂ => (z - e₀)⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (tendsto_sub_const_cobounded e₀)
  have h3 := (h1.comp h2).neg.sub_const 2
  rw [show (- -1 - 2 : ℂ) = -1 by norm_num] at h3
  refine h3.congr' ?_
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, z ∉ E := Bornology.isBounded_def.1 hE.isBounded
  filter_upwards [hev] with z hz
  have hne : z - e₀ ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h]; exact h0)
  have hz' : (z - e₀)⁻¹ ∉ E' := fun h => hz ((hm z (sub_ne_zero.1 hne)).2 h)
  have hd : HasDerivAt (fun x => (x - e₀)⁻¹) (-1 / (z - e₀) ^ 2) z :=
    ((hasDerivAt_id' z).sub_const e₀).fun_inv hne
  have hd2 : HasDerivAt (fun x => x - e₀) 1 z := (hasDerivAt_id' z).sub_const e₀
  have hl := (lam_facts hU hf hn hz').2.2.1
  have hev2 :
    (fun y => Real.log (lam Eᶜ y)) =ᶠ[𝓝 z] fun y =>
      Real.log (lam E'ᶜ (y - e₀)⁻¹) + -2 * Real.log ‖y - e₀‖ :=
    by
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hz] with y hy
    have hy0 : y - e₀ ≠ 0 := fun h => hy (by rw [sub_eq_zero.1 h]; exact h0)
    have hy' : (y - e₀)⁻¹ ∉ E' := fun h => hy ((hm y (sub_ne_zero.1 hy0)).2 h)
    rw [lam_inv hE.isClosed hf.isClosed h0 h0' hm hy,
      Real.log_mul (lam_facts hU hf hn hy').1.ne'
        (by have := norm_pos_iff.2 (inv_ne_zero hy0); positivity),
      Real.log_pow, norm_inv, Real.log_inv]
    push_cast; ring
  have d1 := diff_log_norm hd2 hne
  have d2 : DifferentiableAt ℝ (fun y => Real.log (lam E'ᶜ (y - e₀)⁻¹)) z :=
    DifferentiableAt.comp (g := fun y => Real.log (lam E'ᶜ y)) (f := fun y => (y - e₀)⁻¹) z
      hl (hd.differentiableAt.restrictScalars ℝ)
  have h4 : V E z = V E' (z - e₀)⁻¹ * (-1 / (z - e₀) ^ 2) + (-2 : ℝ) * (1 / (z - e₀)) := by
    rw [V, W_congr hev2,
      W_add (u := fun y => Real.log (lam E'ᶜ (y - e₀)⁻¹)) (v := fun y =>
        -2 * Real.log ‖y - e₀‖) d2 (d1.const_mul _),
      W_comp (u := fun y => Real.log (lam E'ᶜ y)) hd hl,
      W_real (u := fun x => Real.log ‖x - e₀‖) (k := fun s : ℝ => -2 * s) d1
        (((hasDerivAt_id' _).const_mul (-2 : ℝ)).congr_deriv (mul_one _)),
      W_log_norm hd2 hne];
    rfl
  rw [h4]
  simp only [Function.comp_apply, sub_zero]
  push_cast
  field_simp
  ring

/-- the lower bound of the density near a puncture, with an additive constant -/
theorem additive (hU : CoverFacts.PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial)
    (he : e ∈ E) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] e, 1 / (lam Eᶜ z * ‖z - e‖) ≤ C + |Real.log ‖z - e‖| :=
  by
  obtain ⟨q, h⟩ := PlaneRest.cuspChart hU E hE hEn e he
  have hd0 := h.deriv_ne
  set S := dslope q 0 with hS
  have hSd : DifferentiableAt ℂ S 0 :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2
          h.diff).differentiableAt
      (ball_mem_nhds _ one_pos)
  have hS0 : S 0 = deriv q 0 := dslope_same _ _
  have hS1 : ∀ t : ℂ, t ≠ 0 → S t * t = q t - e := fun t ht => by
    rw [hS, dslope_of_ne _ ht, slope_def_field, h.zero, sub_zero, div_mul_cancel₀ _ ht]
  have hRd : DifferentiableAt ℂ (fun t => deriv q t / S t) 0 :=
    (h.analyticAt h00).deriv.differentiableAt.fun_div hSd (by rwa [hS0])
  obtain ⟨K, hK⟩ := hRd.isBigO_sub.bound
  have hK' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖deriv q t / S t - 1‖ ≤ (|K| + 1) * ‖t‖ :=
    (hK.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
      by
      rw [hS0, div_self hd0, sub_zero] at ht
      exact
        ht.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (norm_nonneg _))
  have hl0 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), -((|K| + 1) * (‖t‖ * Real.log ‖t‖)) < 1 :=
    by
    have : ContinuousAt (fun t : ℂ => -((|K| + 1) * (‖t‖ * Real.log ‖t‖))) 0 :=
      ((Real.continuous_mul_log.comp continuous_norm).const_mul _).neg.continuousAt
    exact (this.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds
  have hS2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < ‖S t‖ ∧ ‖S t‖ < ‖deriv q 0‖ + 1 :=
    ((hSd.continuousAt.norm.eventually_const_lt
              (by beta_reduce; rw [hS0]; exact norm_pos_iff.2 hd0)).and
          (hSd.continuousAt.norm.eventually_lt_const
            (by beta_reduce; rw [hS0]; linarith))).filter_mono
      nhdsWithin_le_nhds
  refine ⟨Real.log (‖deriv q 0‖ + 1) + 1, punct_le h ?_⟩
  rw [mem_map]
  filter_upwards [ev_disk, hK', hl0, hS2] with t ht h1 h2 h3
  have h4 := h.lam_mul hE.isClosed ht.1 ht.2
  have htn := norm_pos_iff.2 ht.2
  have hL : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg htn (mem_ball_zero_iff.1 ht.1))
  have hd := norm_pos_iff.2 (chart_deriv_ne h ht.1 ht.2)
  have hlam := (lam_facts hU hE hEn (h.maps t ht.1 ht.2)).1
  change 1 / (lam Eᶜ (q t) * ‖q t - e‖) ≤ _ + |Real.log ‖q t - e‖|
  rw [← hS1 t ht.2, norm_mul, Real.log_mul h3.1.ne' htn.ne']
  have h5 : 1 / (lam Eᶜ (q t) * (‖S t‖ * ‖t‖)) = ‖deriv q t / S t‖ * -Real.log ‖t‖ :=
    by
    rw [eq_div_iff (by positivity)] at h4
    rw [norm_div, div_eq_iff (by have := h3.1; positivity)]
    have := h3.1.ne'
    field_simp
    linarith
  have h6 : ‖deriv q t / S t‖ ≤ 1 + (|K| + 1) * ‖t‖ :=
    by
    have := norm_add_le (deriv q t / S t - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have h7 : Real.log ‖S t‖ ≤ Real.log (‖deriv q 0‖ + 1) := Real.log_le_log h3.1 h3.2.le
  have h8 := neg_abs_le (Real.log ‖S t‖ + Real.log ‖t‖)
  rw [h5]
  have h9 := mul_le_mul_of_nonneg_right h6 hL.le
  nlinarith

end MLC.Gauss
