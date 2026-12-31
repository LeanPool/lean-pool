/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RayLB
public import LeanPool.MandelbrotLocalConnectivity.RayLD

/-!
# The number of rays at a repelling point

`x` is a repelling fixed point of `F = f^l`, with multiplier `μ`.
* `ply`: **the length-area bound** for `M` backward orbits of rays at `x` whose angles stay apart:
  `M log |μ| ≤ 2 l log 2`. (The easy half of the Pommerenke-Levin-Yoccoz inequality.)
* `periodic_of_repelling`: every ray that lands at `x` is periodic;
* `card_rays`: at most `2 l log 2 / log |μ|` rays land at `x`.

The proof is written out in `notes-review/RaysLand-proof.md`, step 5.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.RayL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ

variable {c : ℂ} {Φ : ℂ → ℂ}

/-! ## 1. Sectors -/

lemma line_im (s a : ℝ) : ((s : ℂ) + a * I).im = a := by simp
lemma line_re (s a : ℝ) : ((s : ℂ) + a * I).re = s := by simp
lemma line_str {a : ℝ} (ha : |a| < π / 2) (s : ℝ) : (s + a * I : ℂ) ∈ Str := by
  change |((s : ℂ) + a * I).im| < π / 2; rwa [line_im]

/-- **If a ray lands, so do the sectors around it.** -/
lemma ld_sector (hΦ : Boettcher c Φ) {b : ℝ} {x : ℂ} (h : Ld (Crossing.rayG Φ) b x) {α : ℝ}
    (hα : α < π / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ≤ (0 : ℝ), ∀ w : ℂ, |w.im| ≤ α → w.re ≤ S → ‖psi Φ b w - x‖ < ε :=
  by
  obtain ⟨S, hS0, hS⟩ :=
    small_step hΦ (KJ_nonempty c) hα (ε := ε / (2 * (|α| + 1))) (by positivity)
  obtain ⟨S', hS'⟩ :=
    eventually_atBot.1 ((Metric.tendsto_nhds.1 (ld_iff.1 h)) (ε / 2) (by positivity))
  refine ⟨min S S', (min_le_left _ _).trans hS0, fun w hw hs => ?_⟩
  have hα0 : 0 ≤ α := (abs_nonneg _).trans hw
  have h1 :=
    hS b w w.re hw (by rw [ofReal_im, abs_zero]; exact hα0) (hs.trans (min_le_left _ _))
      (by rw [ofReal_re]; exact hs.trans (min_le_left _ _))
  have h2 : w - (w.re : ℂ) = w.im * I := by apply Complex.ext <;> simp
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h1
  have h3 : ε / (2 * (|α| + 1)) * |w.im| ≤ ε / 2 := by
    rw [abs_of_nonneg hα0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h4 := hS' w.re (hs.trans (min_le_right _ _))
  rw [dist_eq_norm] at h4
  have h5 := norm_add_le (psi Φ b w - psi Φ b w.re) (psi Φ b w.re - x)
  rw [sub_add_sub_cancel] at h5; linarith

/--
the logarithm of `psi - x` on the strip, for `x ∈ K`; its derivative is bounded on smaller strips
-/
lemma exists_logpsi (hΦ : Boettcher c Φ) (b : ℝ) {x : ℂ} (hx : Gr c x = 0) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G Str ∧
        (∀ w ∈ Str, exp (G w) = psi Φ b w - x) ∧
          ∀ α < π / 2,
            ∀ s ≤ (0 : ℝ),
              ∀ a : ℝ,
                |a| ≤ α → |(G (s + a * I)).re - (G s).re| ≤ 4 / min (π / 2 - α) 1 * α :=
  by
  have hc : Convex ℝ Str :=
    by
    have : Str = imLm ⁻¹' Ioo (-(π / 2)) (π / 2) := by ext w; simp [Str, abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have hne : ∀ w ∈ Str, psi Φ b w - x ≠ 0 := fun w hw h =>
    by
    have h1 := psi_Gr hΦ b hw
    rw [sub_eq_zero.1 h, hx] at h1; linarith [re_exp_pos hw]
  have : ContractibleSpace Str := Convex.contractibleSpace hc ⟨0, by simpa using real_str 0⟩
  have hsc : IsSimplyConnected Str := (inferInstance : SimplyConnectedSpace Str)
  obtain ⟨G, hG, he⟩ := exists_log str_open hsc ((psi_diff hΦ b).sub_const x) hne
  refine ⟨G, hG, he, fun α hα s hs a ha => ?_⟩
  have hα0 : 0 ≤ α := (abs_nonneg _).trans ha
  set r := min (π / 2 - α) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  let V : Set ℂ := {v | |v.im| ≤ α} ∩ {v | v.re ≤ 0}
  have hV : Convex ℝ V := str_convex.inter ((convex_Iic _).linear_preimage reLm)
  have hVS : V ⊆ Str := fun v hv => lt_of_le_of_lt hv.1 hα
  have h1 :=
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := V) (f := G) (C := 4 / r) (x :=
      (s : ℂ)) (y := (s + a * I : ℂ))
      (fun v hv => hG.differentiableAt (str_open.mem_nhds (hVS hv)))
      (fun v hv => by
        have hvS := hVS hv
        have h2 : HasDerivAt (fun w => exp (G w)) (exp (G v) * deriv G v) v :=
          (hG.differentiableAt (str_open.mem_nhds hvS)).hasDerivAt.cexp
        have h3 : HasDerivAt (fun w => psi Φ b w - x) (deriv (psi Φ b) v) v :=
          ((psi_diff hΦ b).differentiableAt (str_open.mem_nhds hvS)).hasDerivAt.sub_const x
        have h4 :=
          h2.unique
            (h3.congr_of_eventuallyEq
              (by filter_upwards [str_open.mem_nhds hvS] with w hw using he w hw))
        have h5 :=
          koebe_ray hΦ (KJ_nonempty c) b hr0 (min_le_right _ _) (w := v)
            (by have : |v.im| ≤ α := hv.1; have := min_le_left (π / 2 - α) 1; linarith) hv.2
        have h6 := infDist_le_dist_of_mem (x := psi Φ b v) (show x ∈ KJ c from hx)
        rw [dist_eq_norm] at h6
        rw [← h4, norm_mul, he v hvS] at h5
        have h7 : 0 < ‖psi Φ b v - x‖ := norm_pos_iff.2 (hne v hvS)
        rw [le_div_iff₀ hr0]
        refine le_of_mul_le_mul_right ?_ h7
        linarith)
      hV
      ⟨by change |(s : ℂ).im| ≤ α; rw [ofReal_im, abs_zero]; exact hα0, by
        change (s : ℂ).re ≤ 0; rwa [ofReal_re]⟩
      ⟨by change |((s : ℂ) + a * I).im| ≤ α; rwa [line_im], by change ((s : ℂ) + a * I).re ≤ 0; rwa
          [line_re]⟩
  rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h1
  rw [← sub_re]
  exact (abs_re_le_norm _).trans (h1.trans (by gcongr))

/-! ## 2. Near the repelling point -/

/-- the distance to a repelling fixed point is multiplied by nearly `|μ|` -/
lemma rep_ball {F : ℂ → ℂ} {x μ : ℂ} (hF : HasDerivAt F μ x) (hx : F x = x)
    {u v : ℝ} (hu : u < ‖μ‖) (hv : ‖μ‖ < v) :
    ∃ ρ > 0,
      ∀ z, ‖z - x‖ ≤ ρ → u * ‖z - x‖ ≤ ‖F z - x‖ ∧ ‖F z - x‖ ≤ v * ‖z - x‖ :=
  by
  have h1 :=
    (hasDerivAt_iff_isLittleO.1 hF).def (lt_min (sub_pos.2 hu) (sub_pos.2 hv))
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨ρ / 2, by positivity, fun z hz => ?_⟩
  have h3 := h2 z (mem_ball_iff_norm.2 (by linarith))
  rw [hx, smul_eq_mul] at h3
  have h4 := norm_sub_norm_le ((z - x) * μ) (F z - x)
  have h5 := norm_sub_norm_le (F z - x) ((z - x) * μ)
  rw [norm_sub_rev ((z - x) * μ)] at h4
  rw [norm_mul] at h4 h5
  have h6 : min (‖μ‖ - u) (v - ‖μ‖) * ‖z - x‖ ≤ (‖μ‖ - u) * ‖z - x‖ := by
    gcongr; exact min_le_left _ _
  have h7 : min (‖μ‖ - u) (v - ‖μ‖) * ‖z - x‖ ≤ (v - ‖μ‖) * ‖z - x‖ := by
    gcongr;
    exact min_le_right _ _
  constructor <;> linarith

lemma low {F : ℂ → ℂ} {x : ℂ} {v ρ c₀ : ℝ} (hv : 1 < v) (hc0 : 0 < c₀) (hcρ : c₀ ≤ ρ)
    (h : ∀ z, ‖z - x‖ ≤ ρ → ‖F z - x‖ ≤ v * ‖z - x‖) (n : ℕ) {z : ℂ}
    (hz : c₀ ≤ ‖F^[n] z - x‖) : c₀ / v ^ n ≤ ‖z - x‖ :=
  by
  have hv0 : 0 < v := by linarith
  induction n generalizing z with
  | zero => simpa using hz
  | succ n
    ih =>
    have h1 := ih (z := F z) (by rwa [Function.iterate_succ_apply] at hz)
    rcases le_or_gt ‖z - x‖ ρ with h2 | h2
    · rw [pow_succ, ← div_div, div_le_iff₀ hv0]; linarith [h z h2]
    · exact ((div_le_self hc0.le (one_le_pow₀ hv.le)).trans hcρ).trans h2.le

/--
**The lower part of the strips**: the sectors of the backward orbit are contracted to `x`.
-/
lemma down (hΦ : Boettcher c Φ) {l : ℕ} {x : ℂ} {u ρ α S : ℝ} (hu : 1 < u) (hρ : 0 < ρ)
    (hα : α < π / 2) (hF : ∀ z, ‖z - x‖ ≤ ρ → u * ‖z - x‖ ≤ ‖(f c)^[l] z - x‖) {b : ℕ → ℝ}
    (hb : ∀ k, ∃ m : ℤ, 2 ^ l * b (k + 1) = b k + m)
    (hbl : ∀ k, Ld (Crossing.rayG Φ) (b k) x)
    (h0 : ∀ s ≤ S, ∀ a : ℝ, |a| ≤ α → ‖psi Φ (b 0) (s + a * I) - x‖ ≤ ρ) (n : ℕ) :
    ∀ s ≤ S - n * (l * Real.log 2),
      ∀ a : ℝ, |a| ≤ α → ‖psi Φ (b n) (s + a * I) - x‖ ≤ ρ / u ^ n :=
  by
  have hu0 : 0 < u := by linarith
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro s hs a ha
    push_cast at hs
    have haS := fun s : ℝ => line_str (lt_of_le_of_lt ha hα) s
    let v : ℝ → ℝ := fun s => ‖psi Φ (b (n + 1)) (s + a * I) - x‖
    have hv : Continuous v :=
      (((psi_diff hΦ _).continuousOn.comp_continuous (f := fun s : ℝ => (s + a * I : ℂ))
              (by fun_prop) haS).sub
          continuous_const).norm
    have hstep :
      ∀ s' ≤ S - (n + 1) * (l * Real.log 2),
        ‖(f c)^[l] (psi Φ (b (n + 1)) (s' + a * I)) - x‖ ≤ ρ / u ^ n :=
      fun s' hs' => by
      obtain ⟨m, hm⟩ := hb n
      rw [psi_step hΦ l _ (haS s'), hm, psi_add]
      have := ih (s' + l * Real.log 2) (by linarith) a ha
      rwa [show
          ((s' + l * Real.log 2 : ℝ) : ℂ) + a * I = s' + a * I + ((l * Real.log 2 : ℝ) : ℂ)
          by push_cast; ring] at
        this
    have hin : ∀ s' ≤ S - (n + 1) * (l * Real.log 2), v s' ≤ ρ := fun s' hs' =>
      by
      by_contra! hcon
      obtain ⟨S', -, hS'⟩ := ld_sector hΦ (hbl (n + 1)) hα hρ
      have h1 : v (min S' s') < ρ :=
        hS' _ (by rwa [line_im]) (by rw [line_re]; exact min_le_left _ _)
      obtain ⟨s₁, hs₁, h2⟩ :=
        intermediate_value_Icc (min_le_right S' s') hv.continuousOn ⟨h1.le, hcon.le⟩
      have h3 := hF _ (show ‖psi Φ (b (n + 1)) (s₁ + a * I) - x‖ ≤ ρ from h2.le)
      have h4 := hstep s₁ (hs₁.2.trans hs')
      rw [show ‖psi Φ (b (n + 1)) (s₁ + a * I) - x‖ = ρ from h2] at h3
      have h5 : ρ / u ^ n ≤ ρ := div_le_self hρ.le (one_le_pow₀ hu.le)
      nlinarith
    have h1 := hF _ (hin s hs)
    rw [pow_succ, ← div_div, le_div_iff₀ hu0]; linarith [hstep s hs]

/-- the first time that a ray leaves a small disk -/
lemma exists_top (hΦ : Boettcher c Φ) {b : ℝ} {x : ℂ} (hl : Ld (Crossing.rayG Φ) b x)
    {ρ : ℝ} (hρ : 0 < ρ) (hG : ∀ z, ‖z - x‖ ≤ ρ → Gr c z < 1) :
    ∃ t ≤ (0 : ℝ), ‖psi Φ b t - x‖ = ρ ∧ ∀ s ≤ t, ‖psi Φ b s - x‖ ≤ ρ :=
  by
  let v : ℝ → ℝ := fun s => ‖psi Φ b s - x‖
  have hv : Continuous v := ((psi_cont hΦ b).sub continuous_const).norm
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 (ld_iff.1 hl)) ρ hρ)
  have hS' : ∀ s ≤ S, v s < ρ := fun s hs => by have := hS s hs; rwa [dist_eq_norm] at this
  have h0 : ρ < v 0 := by
    by_contra! h
    have := hG _ h
    rw [psi_Gr hΦ b (real_str 0)] at this; simp at this
  let Z : Set ℝ := {s | ρ ≤ v s}
  have hZc : IsClosed Z := isClosed_le continuous_const hv
  have hZb : BddBelow Z :=
    ⟨S, fun s hs => by by_contra! h; exact absurd (hS' s h.le) (not_lt.2 hs)⟩
  have hZm := hZc.csInf_mem ⟨0, h0.le⟩ hZb
  set t := sInf Z
  have ht : ∀ s < t, v s < ρ := fun s hs =>
    not_le.1 fun h => absurd (csInf_le hZb h) (not_le.2 hs)
  have h1 : v t ≤ ρ :=
    by
    have h2 : Tendsto v (𝓝[<] t) (𝓝 (v t)) :=
      hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact
      le_of_tendsto h2
        (by filter_upwards [self_mem_nhdsWithin] with s hs using (ht s hs).le)
  exact
    ⟨t, csInf_le hZb h0.le, le_antisymm h1 hZm, fun s hs => by
      rcases hs.lt_or_eq with h | rfl; exacts [(ht s h).le, h1]⟩

/-! ## 3. The length-area bound -/

lemma quad_lim {a u v C B T C₁ C₂ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, a * (n * u - C) ^ 2 ≤ B * (n * v + C₂) * (n * T + C₁)) :
    a * u ^ 2 ≤ B * v * T :=
  by
  have i : ∀ C : ℝ, Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := fun C =>
    tendsto_const_div_atTop_nhds_zero_nat C
  have h1 : Tendsto (fun n : ℕ => a * (u - C / n) ^ 2) atTop (𝓝 (a * (u - 0) ^ 2)) :=
    ((tendsto_const_nhds.sub (i C)).pow 2).const_mul a
  have h2 :
    Tendsto (fun n : ℕ => B * (v + C₂ / n) * (T + C₁ / n)) atTop
      (𝓝 (B * (v + 0) * (T + 0))) :=
    ((tendsto_const_nhds.add (i C₂)).const_mul B).mul (tendsto_const_nhds.add (i C₁))
  rw [sub_zero] at h1; rw [add_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn h0
  have h3 : (0 : ℝ) < n := by exact_mod_cast h0
  have e1 : a * (u - C / n) ^ 2 = a * (n * u - C) ^ 2 / n ^ 2 := by field_simp
  have e2 : B * (v + C₂ / n) * (T + C₁ / n) = B * (n * v + C₂) * (n * T + C₁) / n ^ 2 := by
    field_simp
  rw [e1, e2]; gcongr

/-- the bound for strips of half-width `α < π/2`, and with approximate multipliers -/
lemma ply_aux (hΦ : Boettcher c Φ) {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x) {M : ℕ}
    {b : Fin M → ℕ → ℝ} (hb : ∀ i k, ∃ m : ℤ, 2 ^ l * b i (k + 1) = b i k + m)
    (hbl : ∀ i k, Ld (Crossing.rayG Φ) (b i k) x) {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → ∀ k,
        ∀ m : ℤ, δ ≤ |b i k - b j k - m|)
    {u v α : ℝ} (hu : 1 < u) (hu' : u < ‖deriv (f c)^[l] x‖) (hv : ‖deriv (f c)^[l] x‖ < v)
        (hα0 : 0 < α) (hα : α < π / 2) (hxK : Gr c x = 0) :
    (M : ℝ) * (2 * α) * Real.log u ^ 2 ≤ 2 * π * Real.log v * (l * Real.log 2) := by
  have hv1 : 1 < v := hu.trans (hu'.trans hv)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  set T := l * Real.log 2 with hT
  have hT0 : 0 < T := mul_pos (by exact_mod_cast hl) (Real.log_pos one_lt_two)
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hcosa : ∀ a : ℝ, |a| ≤ α → Real.cos α ≤ Real.cos a := fun a ha => by
    rw [← Real.cos_abs a]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ha
  have hGc := Delay.Gr_continuous c
  obtain ⟨ρ₀, hρ₀, hρF⟩ := rep_ball ((iter_diff c l x).hasDerivAt) hx hu' hv
  -- the disk
  set g := min (1 / 2) (Real.cos α * min δ 1) with hg
  have hg0 : 0 < g := by positivity
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((hGc.tendsto x).eventually
      (gt_mem_nhds (show Gr c x < g by rw [hxK]; exact hg0)))
  set ρ := min ρ₀ (ρ₁ / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hGρ : ∀ z, ‖z - x‖ ≤ ρ → Gr c z < g := fun z hz => h1 z (mem_ball_iff_norm.2 (by
      linarith [hz.trans (min_le_right _ _)]))
  have hFρ : ∀ z, ‖z - x‖ ≤ ρ → u * ‖z - x‖ ≤ ‖(f c)^[l] z - x‖ ∧ ‖(f c)^[l] z - x‖ ≤ v * ‖z - x‖
      := fun z hz => hρF z (hz.trans (min_le_left _ _))
  set C := 4 / min (π / 2 - α) 1 * α with hC
  have hr0 : 0 < min (π / 2 - α) 1 := lt_min (by linarith) one_pos
  have hC0 : 0 ≤ C := by positivity
  set ρ' := ρ * Real.exp (-C) with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'ρ : ρ' ≤ ρ := mul_le_of_le_one_right hρ0.le (Real.exp_le_one_iff.2 (by linarith))
  have hlogρ' : Real.log ρ' = Real.log ρ - C := by rw [hρ', Real.log_mul
      hρ0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  -- the bottom
  have h2 : ∀ i, ∃ S ≤ (0 : ℝ), ∀ w : ℂ, |w.im| ≤ α → w.re ≤ S → ‖psi Φ (b i 0) w - x‖ < ρ' :=
      fun i => ld_sector hΦ (hbl i 0) hα hρ'0
  choose S₀ hS₀ hS₁ using h2
  obtain ⟨S, hS0, hS⟩ : ∃ S ≤ (0 : ℝ), ∀ i, S ≤ S₀ i := by
    rcases isEmpty_or_nonempty (Fin M) with he | he
    · exact ⟨0, le_rfl, fun i => he.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min S₀
      exact ⟨S₀ i, hS₀ i, hi⟩
  have hdown := fun i n => down hΦ (l := l) hu hρ'0 hα (fun z hz => (hFρ z (hz.trans
      hρ'ρ)).1) (hb i) (hbl i) (S := S) (fun s hs a ha => (hS₁ i _ (by rwa [line_im])
      (by rw [line_re]; exact hs.trans (hS i))).le) n
  -- the tops
  have h3 := fun i n => exists_top hΦ (hbl i n) hρ'0 fun z hz => (hGρ z (hz.trans hρ'ρ)).trans_le
      ((min_le_left _ _).trans (by norm_num))
  choose t ht0 ht1 ht2 using h3
  -- the logarithms
  have h4 := fun i n => exists_logpsi hΦ (b i n) hxK
  choose G hG hGe hGC using h4
  have hGre : ∀ i n, ∀ w ∈ Str, (G i n w).re = Real.log ‖psi Φ (b i n) w - x‖ := fun i n w hw =>
      by rw [← hGe i n w hw, norm_exp, Real.log_exp]
  have hpos : ∀ i n, ∀ w ∈ Str, 0 < ‖psi Φ (b i n) w - x‖ := fun i n w hw =>
      by rw [← hGe i n w hw]; exact norm_pos_iff.2 (exp_ne_zero _)
  -- the rectangles are in the disk
  have hrect : ∀ i n, ∀ s ≤ t i n, ∀ a : ℝ, |a| ≤ α → ‖psi Φ (b i n) (s + a * I) - x‖ ≤ ρ :=
      fun i n s hs a ha => by
    have hw := line_str (lt_of_le_of_lt ha hα) s
    have h5 := (abs_le.1 (hGC i n α hα s (hs.trans (ht0 i n)) a ha)).2
    rw [hGre i n _ hw, hGre i n _ (real_str s)] at h5
    have h6 := Real.log_le_log (hpos i n _ (real_str s)) (ht2 i n s hs)
    exact (Real.log_le_log_iff (hpos i n _ hw) hρ0).1 (by rw [hlogρ'] at h6; linarith)
  -- a lower bound
  set g₀ := Real.exp S * Real.cos α with hg₀
  have hg₀0 : 0 < g₀ := by positivity
  obtain ⟨c₁, hc₁, h5⟩ := Metric.eventually_nhds_iff_ball.1 ((hGc.tendsto x).eventually
      (gt_mem_nhds (show Gr c x < g₀ by rw [hxK]; exact hg₀0)))
  set c₀ := min c₁ ρ with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc₁ hρ0
  have hlow : ∀ i, ∀ n : ℕ, ∀ s, S - n * T ≤ s → ∀ a : ℝ, |a| ≤ α → c₀ / v ^ n ≤ ‖psi Φ (b i n)
      (s + a * I) - x‖ := fun i n s hs a ha => by
    have hw := line_str (lt_of_le_of_lt ha hα) s
    refine low hv1 hc₀0 (min_le_right _ _) (fun z hz => (hFρ z hz).2) n ?_
    rw [← Function.iterate_mul]
    refine (min_le_left _ _).trans (not_lt.1 fun h => ?_)
    have h6 := h5 _ (mem_ball_iff_norm.2 h)
    have h7 : exp ((s : ℂ) + a * I) = exp (s + a * I) := rfl
    rw [Gr_iter, psi_Gr hΦ _ hw, exp_re, line_re, line_im] at h6
    have h8 : (2 : ℝ) ^ (l * n) = Real.exp (n * T) := by
      rw [hT, show (n : ℝ) * (l * Real.log 2) = ((l * n : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log two_pos]
    rw [h8, ← mul_assoc, ← Real.exp_add] at h6
    have h9 : Real.exp S ≤ Real.exp (n * T + s) := Real.exp_le_exp.2 (by linarith)
    have h10 : g₀ ≤ Real.exp (n * T + s) * Real.cos a := mul_le_mul h9 (hcosa a ha)
        hcos.le (Real.exp_pos _).le
    linarith
  -- disjointness
  have hdis : ∀ i j n, ∀ s s' a a' : ℝ, s ≤ t i n → s' ≤ t j n → |a| ≤ α → |a'| ≤ α → psi Φ (b i
      n) (s + a * I) = psi Φ (b j n) (s' + a' * I) → ∃ m : ℤ, exp (s + a * I : ℂ)
      + 2 * π * I * b i n = exp (s' + a' * I : ℂ) + 2 * π * I * b j n + m * (2 * π * I) ∧
      |b i n - b j n - m| < min δ 1 := fun i j n s s' a a' hs hs' ha ha' e => by
    have hw := line_str (lt_of_le_of_lt ha hα) s
    have hw' := line_str (lt_of_le_of_lt ha' hα) s'
    obtain ⟨m, hm⟩ := psi_eq hΦ hw hw' e
    refine ⟨m, hm, ?_⟩
    have im : ∀ (i : Fin M) (s a : ℝ), s ≤ t i n → |a| ≤ α → |(exp (s + a * I : ℂ)).im| < min δ 1
        := fun i s a hs ha => by
      have hw := line_str (lt_of_le_of_lt ha hα) s
      have h6 := (hGρ _ (hrect i n s hs a ha)).trans_le (min_le_right _ _)
      rw [psi_Gr hΦ _ hw, exp_re, line_re, line_im] at h6
      rw [Complex.exp_im, line_re, line_im, abs_mul, abs_of_pos (Real.exp_pos s)]
      have h7 : Real.exp s * |Real.sin a| ≤ Real.exp s := mul_le_of_le_one_right (Real.exp_pos
          _).le (Real.abs_sin_le_one a)
      have h8 : Real.exp s * Real.cos α ≤ Real.exp s * Real.cos a := by gcongr; exact hcosa a ha
      refine h7.trans_lt (lt_of_mul_lt_mul_right ?_ hcos.le)
      linarith
    have h6 := congrArg Complex.im hm
    have h7 : 2 * π * (b i n - b j n - m) = (exp (s' + a' * I : ℂ)).im - (exp (s + a * I : ℂ)).im
        := by
      simp only [add_im, mul_im, intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, ofReal_re,
          ofReal_im, I_re, I_im] at h6 ⊢
      linarith
    have h8 := abs_sub (exp (s' + a' * I : ℂ)).im (exp (s + a * I : ℂ)).im
    rw [← h7, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h8
    have h9 := im i s a hs ha; have h10 := im j s' a' hs' ha'
    have h11 := Real.pi_gt_three
    nlinarith [abs_nonneg (b i n - b j n - m)]
  -- length and area
  have hlu : 0 < Real.log u := Real.log_pos hu
  have key : ∀ᶠ n : ℕ in atTop, (M : ℝ) * (2 * α) * (n * Real.log u - C) ^ 2 ≤ 2 * π * (n *
      Real.log v + (Real.log ρ - Real.log c₀ + 2)) * (n * T + -S) := by
    have h6 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log u) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hlu
    filter_upwards [h6.eventually_ge_atTop C, eventually_gt_atTop 0] with n hn hn0
    have hnT : 0 < n * T - S := by
      have h7 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have := mul_pos h7 hT0
      linarith
    set D := n * Real.log u - C with hD
    have hD0 : 0 ≤ D := by linarith
    have hun : 1 < u ^ n := one_lt_pow₀ hu hn0.ne'
    have hst : ∀ i, S - n * T < t i n := fun i => by
      by_contra! h
      have h7 := hdown i n (t i n) h 0 (by rw [abs_zero]; exact hα0.le)
      rw [ofReal_zero, zero_mul, add_zero, ht1] at h7
      exact absurd h7 (not_le.2 (div_lt_self hρ'0 hun))
    have hmem : ∀ i, ∀ z ∈ Ioo (S - n * T) (t i n) ×ℂ Ioo (-α) α, z ∈ Str ∧ z = (z.re : ℂ)
        + z.im * I ∧ S - n * T ≤ z.re ∧ z.re ≤ t i n ∧ |z.im| ≤ α := fun i z hz =>
      ⟨lt_trans (abs_lt.2 hz.2) hα, (re_add_im z).symm, hz.1.1.le, hz.1.2.le, (abs_lt.2 hz.2).le⟩
    have h7 := strips (ι := Fin M) (G := fun i => G i n) (s := fun _ => S - n * T) (t :=
        fun i => t i n) (D := fun _ => D) (α := α) (A := Real.log (c₀ / v ^ n) - 1) (B :=
        Real.log ρ + 1) hst hα0.le (fun _ => hD0) (U := fun _ => Str)
      (fun _ => str_open) (fun i => hG i n) (fun i z hz => lt_trans (abs_lt.2 hz.2) hα)
      (fun i a ha => by
        have ha' : |a| ≤ α := (abs_lt.2 ha).le
        have hw := line_str (lt_of_le_of_lt ha' hα) (t i n)
        have hw' := line_str (lt_of_le_of_lt ha' hα) (S - n * T)
        refine le_trans ?_ (abs_re_le_norm _)
        rw [sub_re, hGre i n _ hw']
        have h8 := (abs_le.1 (hGC i n α hα (t i n) (ht0 i n) a ha')).1
        rw [hGre i n _ (real_str _), ht1] at h8
        have h9 := Real.log_le_log (hpos i n _ hw') (hdown i n (S - n * T) le_rfl a ha')
        rw [Real.log_div hρ'0.ne' (by positivity), Real.log_pow] at h9
        refine le_trans ?_ (le_abs_self _)
        linarith)
      (fun i z hz w hw e => by
        obtain ⟨z1, z2, z3, z4, z5⟩ := hmem i z hz; obtain ⟨w1, w2, w3, w4, w5⟩ := hmem i w hw
        have e' : psi Φ (b i n) z = psi Φ (b i n) w :=
          by have : exp (G i n z) = exp (G i n w) := e; rw [hGe i n z
          z1, hGe i n w w1] at this; exact sub_left_injective this
        rw [z2, w2] at e'
        obtain ⟨m, hm, h8⟩ := hdis i i n _ _ _ _ z4 w4 z5 w5 e'
        rw [sub_self, zero_sub, abs_neg] at h8
        have h9 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h8.trans_le (min_le_right _ _))
        rw [← z2, ← w2, h9] at hm
        refine exp_inj_str z1 w1 ?_
        push_cast at hm; linear_combination hm)
      (fun i j hij z hz w hw e => by
        obtain ⟨z1, z2, z3, z4, z5⟩ := hmem i z hz; obtain ⟨w1, w2, w3, w4, w5⟩ := hmem j w hw
        have e' : psi Φ (b i n) z = psi Φ (b j n) w :=
          by rw [hGe i n z z1, hGe j n w w1] at e; exact sub_left_injective e
        rw [z2, w2] at e'
        obtain ⟨m, hm, h8⟩ := hdis i j n _ _ _ _ z4 w4 z5 w5 e'
        exact absurd (hsep i j hij n m) (not_le.2 (h8.trans_le (min_le_left _ _))))
      (fun i z hz => by
        obtain ⟨z1, z2, z3, z4, z5⟩ := hmem i z hz
        have h8 := hrect i n _ z4 _ z5; have h9 := hlow i n _ z3 _ z5
        rw [← z2] at h8 h9
        rw [hGre i n z z1]
        have h10 := Real.log_le_log (hpos i n z z1) h8
        have h11 := Real.log_le_log (by positivity) h9
        constructor <;> linarith)
      (by
        have h8 : c₀ / v ^ n ≤ ρ := (div_le_self hc₀0.le (one_le_pow₀ hv1.le)).trans (min_le_right
            _ _)
        have h9 := Real.log_le_log (by positivity) h8
        linarith)
    have h8 : ∑ _i : Fin M, 2 * α * (D ^ 2 / (n * T - S)) ≤ ∑ i, 2 * α * (D ^ 2 / (t i n - (S - n
        * T))) := Finset.sum_le_sum fun i _ => by
      have := hst i; have := ht0 i n
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg D) (by linarith)
          (by linarith)) (by linarith)
    have h9 := h8.trans h7
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_div hc₀0.ne'
        (by positivity), Real.log_pow] at h9
    have h10 : (M : ℝ) * (2 * α * (D ^ 2 / (n * T - S))) = M * (2 * α) * D ^ 2 / (n * T - S) :=
        by ring
    rw [h10, div_le_iff₀ hnT] at h9
    calc _ ≤ _ := h9
      _ = _ := by ring
  have := quad_lim key
  linarith

/--
**The length-area bound on the number of rays at a repelling point** (the easy half of the
Pommerenke-Levin-Yoccoz inequality). `M` backward orbits under `θ ↦ 2^l θ` of rays that land at
the repelling fixed point `x` of `f^l`, whose angles
stay apart, satisfy `M log |μ| ≤ 2 l log 2`, `μ` the multiplier. -/
theorem ply (hΦ : Boettcher c Φ) {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hrep : 1 < ‖deriv (f c)^[l] x‖) {M : ℕ} {b : Fin M → ℕ → ℝ}
    (hb : ∀ i k, ∃ m : ℤ, 2 ^ l * b i (k + 1) = b i k + m)
    (hbl : ∀ i k, Ld (Crossing.rayG Φ) (b i k) x) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → ∀ k, ∀ m : ℤ, δ ≤ |b i k - b j k - m|) :
    M * Real.log ‖deriv (f c)^[l] x‖ ≤ 2 * (l * Real.log 2) :=
  by
  have hT0 : 0 < l * Real.log 2 := mul_pos (by exact_mod_cast hl) (Real.log_pos one_lt_two)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Nat.cast_zero, zero_mul]; positivity
  have hxK := ld_mem hΦ (hbl ⟨0, hM⟩ 0)
  set L := ‖deriv (f c)^[l] x‖ with hL
  have hL0 : 0 < L := by linarith
  have h1 :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (M : ℝ) * (2 * (π / 2 - e)) * Real.log (L - e) ^ 2 ≤
        2 * π * Real.log (L + e) * (l * Real.log 2) :=
    by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hrep)),
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos Real.pi_pos))] with e h2 h3 h4
    have h2' : 0 < e := h2
    exact
      ply_aux hΦ hl hx hb hbl hδ hsep (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) hxK
  have c1 :
    ContinuousAt (fun e : ℝ => (M : ℝ) * (2 * (π / 2 - e)) * Real.log (L - e) ^ 2) 0 :=
    by
    refine
      (by fun_prop : ContinuousAt (fun e : ℝ => (M : ℝ) * (2 * (π / 2 - e))) 0).mul
        (ContinuousAt.pow ?_ 2)
    exact ContinuousAt.log (by fun_prop) (by rw [sub_zero]; exact hL0.ne')
  have c2 : ContinuousAt (fun e : ℝ => 2 * π * Real.log (L + e) * (l * Real.log 2)) 0 := by
    refine
      ContinuousAt.mul
        (ContinuousAt.mul continuousAt_const
          (ContinuousAt.log (by fun_prop) (by rw [add_zero]; exact hL0.ne')))
        continuousAt_const
  have h2 :=
    le_of_tendsto_of_tendsto (c1.tendsto.mono_left nhdsWithin_le_nhds)
      (c2.tendsto.mono_left nhdsWithin_le_nhds) h1
  rw [sub_zero, sub_zero, add_zero] at h2
  have h3 : 0 < Real.log L := Real.log_pos hrep
  refine le_of_mul_le_mul_left ?_ (mul_pos Real.pi_pos h3)
  linarith

/-! ## 4. Rays at a repelling point are periodic, and finitely many -/

/-- the orbit of a point with multiplier `≠ 0` misses the critical point -/
lemma orbit_ne0 {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hd : deriv (f c)^[l] x ≠ 0) (j : ℕ) : (f c)^[j] x ≠ 0 :=
  by
  have h1 := orbit_ne hd (j % l) (Nat.mod_lt _ hl)
  rwa [← Nat.mod_add_div j l, Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed hx]

/-- **A ray that lands at a repelling point is periodic.** -/
theorem periodic_of_repelling (hΦ : Boettcher c Φ) (hJ : Fib.Janiszewski) {l : ℕ} (hl : 0 < l)
    {x : ℂ} (hx : (f c)^[l] x = x) (hrep : 1 < ‖deriv (f c)^[l] x‖) {θ : ℝ} (h : Ld (Crossing.rayG
    Φ) θ x) :
    ∃ p : ℕ, 0 < p ∧ ∃ a : ℤ, (2 ^ l) ^ p * θ = θ + a := by
  by_contra! hper
  obtain ⟨b, hb0, hb, hbl⟩ := back_seq hΦ hx h
  have h0 := orbit_ne0 hl hx (norm_pos_iff.1 (by linarith))
  have hL : 0 < Real.log ‖deriv (f c)^[l] x‖ := Real.log_pos hrep
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (l * Real.log 2) / Real.log ‖deriv (f c)^[l] x‖)
  rw [div_lt_iff₀ hL] at hM
  -- the separation of the window
  have h1 := fun s : ℕ => separated hΦ hJ hl h0 hb hbl hx (by rw [hb0]; exact hper) (s := s + 1)
      (Nat.succ_pos s)
  choose δ hδ hsep using h1
  obtain ⟨d, hd, hdδ⟩ : ∃ d > 0, ∀ s ∈ Finset.range M, d ≤ δ s := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ s ∈ Finset.range M, d ≤ δ s := (Filter.eventually_all_finset
        _).2 fun s _ => nhdsWithin_le_nhds ((gt_mem_nhds (hδ s)).mono fun _ h => h.le)
    obtain ⟨d, h2, h3⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h3, h2⟩
  have hlt : ∀ i j : Fin M, i < j → ∀ k, ∀ m : ℤ, d ≤ |b (k + i) - b (k + j) - m| :=
      fun i j hij k m => by
    have h2 : (i : ℕ) < j := hij
    have h3 := hsep (j - i - 1) (k + i) m
    rw [show k + (i : ℕ) + (j - i - 1 + 1) = k + j by omega] at h3
    exact (hdδ _ (Finset.mem_range.2 (by have := j.isLt; omega))).trans h3
  refine absurd (ply hΦ hl hx hrep (b := fun (i : Fin M) k => b (k + i)) (fun i k => ?_)
      (fun i k => hbl _) hd fun i j hij k m => ?_) (not_le.2 hM)
  · rw [show k + 1 + (i : ℕ) = k + i + 1 by ring]; exact hb _
  · rcases lt_or_gt_of_ne hij with h2 | h2
    · exact hlt i j h2 k m
    · have := hlt j i h2 k (-m)
      rwa [show b (k + j) - b (k + i) - ((-m : ℤ) : ℝ) = -(b (k + i) - b (k + j) - m)
          by push_cast; ring, abs_neg] at this

lemma per_mul {N : ℕ} {θ : ℝ} {p : ℕ} (h : ∃ a : ℤ, (N : ℝ) ^ p * θ = θ + a) (q : ℕ) :
    ∃ a : ℤ, (N : ℝ) ^ (p * q) * θ = θ + a :=
  by
  obtain ⟨a, ha⟩ := h
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a + N ^ p * b, ?_⟩
    rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, hb]
    push_cast
    linear_combination ha

end MLC.RayL
