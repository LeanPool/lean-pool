/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRA
public import LeanPool.MandelbrotLocalConnectivity.WakeCA

/-!
# Dynamic rays for all parameters, IV: dependence on the parameter

* `near`: **if the ray of angle `θ` of `f_{c₀}` exists down to the potential `s`, then for all
  near `c`, in `M` or not, it exists down to `s' > s`, and is near the ray of `f_{c₀}` on bounded
  sets of potentials**;
* `dyr_joint`: the ray point is continuous in parameter and potential together;
* `extend`: a ray is continued by a lift of its image under an iterate.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.ParamRays

variable {Y : ℂ → ℂ → ℂ} {c c₀ : ℂ} {θ s t : ℝ}

/-! ## 1. A square root near `1` -/

/-- the square root near `1` -/
noncomputable def rt (q : ℂ) : ℂ := exp (Complex.log q / 2)

lemma slit {q : ℂ} (h : ‖q - 1‖ < 1) : q ∈ slitPlane := by
  refine Or.inl ?_
  have h1 := (abs_re_le_norm (q - 1)).trans_lt h
  rw [sub_re, one_re] at h1
  linarith [(abs_lt.1 h1).1]

lemma rt_sq {q : ℂ} (h : ‖q - 1‖ < 1) : rt q ^ 2 = q := by
  rw [rt, ← exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℂ),
    exp_log (slitPlane_ne_zero (slit h))]

lemma rt_near {q : ℂ} (h : ‖q - 1‖ < 1) : ‖rt q - 1‖ ≤ ‖q - 1‖ :=
  by
  have h1 : 0 ≤ (rt q).re := by
    rw [rt, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have h2 : (Complex.log q / 2).im = arg q / 2 := by
      rw [show Complex.log q / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.log q by push_cast; ring,
        im_ofReal_mul, log_im];
      ring
    rw [h2]
    constructor <;> linarith [neg_pi_lt_arg q, arg_le_pi q]
  have h2 : (rt q - 1) * (rt q + 1) = q - 1 := by linear_combination rt_sq h
  have h3 : 1 ≤ ‖rt q + 1‖ := by
    have := re_le_norm (rt q + 1)
    rw [add_re, one_re] at this; linarith
  rw [← h2, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h3

lemma rt_cont {q : ℂ} (h : ‖q - 1‖ < 1) : ContinuousAt rt q :=
  ((continuousAt_clog (slit h)).div_const 2).cexp

/-! ## 2. Near parameters -/

section
variable (hY : Boe Y)
include hY

/-- above the critical point -/
lemma near_top {s' T ε : ℝ} (θ : ℝ) (hs : Gr c₀ 0 < s') (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 c₀, Gr c 0 < s' ∧ ∀ t ∈ Icc s' T, ‖top Y c θ t - top Y c₀ θ t‖ < ε :=
  by
  have h1 : Continuous fun c => Gr c 0 :=
    by
    have h2 : Continuous fun c : ℂ => (c, (0 : ℂ)) := by fun_prop
    refine Continuous.congr (LitRen.Gr_joint.comp h2) fun c => ?_
    simp only [Function.comp]
  refine
    Filter.Eventually.and ((isOpen_lt h1 continuous_const).mem_nhds hs)
      (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_)
  have h2 : ContinuousAt (fun p : ℂ × ℝ => top Y p.1 θ p.2) (c₀, t) :=
    ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => top Y x.1 x.2.1 x.2.2) (f :=
      fun p : ℂ × ℝ => (p.1, θ, p.2)) (top_cont hY (hs.trans_le ht.1)) (by fun_prop)
  have h3 : ContinuousAt (fun p : ℂ × ℝ => top Y c₀ θ p.2) (c₀, t) :=
    ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => top Y x.1 x.2.1 x.2.2) (f :=
      fun p : ℂ × ℝ => (c₀, θ, p.2)) (top_cont hY (hs.trans_le ht.1)) (by fun_prop)
  have h4 := (h2.sub h3).norm
  refine h4.eventually (gt_mem_nhds ?_)
  simpa using hε

lemma near_aux (m : ℕ) : ∀ (θ s s' T ε : ℝ), 0 ≤ s → s < s' → 0 < ε → Def Y c₀ θ s → Gr c₀ 0 < 2 ^
    m * s' →
    ∀ᶠ c in 𝓝 c₀, Def Y c θ s' ∧ ∀ t ∈ Ioc s' T, ‖dyr Y c θ t - dyr Y c₀ θ t‖ < ε := by
  induction m with
  | zero =>
    intro θ s s' T ε hs hs' hε h hG
    rw [pow_zero, one_mul] at hG
    filter_upwards [near_top hY (T := T) θ hG hε] with c hc
    refine ⟨Def.above hY hc.1.le, fun t ht => ?_⟩
    rw [dyr_top hY (hc.1.trans ht.1), dyr_top hY (hG.trans ht.1)]
    exact hc.2 t ⟨ht.1.le, ht.2⟩
  | succ m ih =>
    intro θ s s' T ε hs hs' hε h hG
    have hG0 := Gr_nonneg c₀ 0
    set r₀ := dyr Y c₀ θ with hr₀
    have hR := h.ray hs
    set t₁ := max s' (Gr c₀ 0) + 1 with ht₁
    have hst : s' < t₁ := (le_max_left _ _).trans_lt (lt_add_one _)
    have hGt : Gr c₀ 0 < t₁ := (le_max_right _ _).trans_lt (lt_add_one _)
    set T₁ := max T t₁ + 1 with hT₁
    have htT : t₁ < T₁ := (le_max_right _ _).trans_lt (lt_add_one _)
    have hTT : T < T₁ := (le_max_left _ _).trans_lt (lt_add_one _)
    have hc0 : ContinuousOn r₀ (Icc s' T₁) := hR.cont.mono fun t ht => hs'.trans_le ht.1
    have hne : (Icc s' T₁).Nonempty := ⟨t₁, hst.le, htT.le⟩
    have hr0 : ∀ t, s < t → r₀ t ≠ 0 := fun t ht => hR.ne t ht 0
    obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc0.norm
    obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc0.norm
    set η := ‖r₀ x₁‖
    set B := ‖r₀ x₂‖
    have hη : 0 < η := norm_pos_iff.2 (hr0 x₁ (hs'.trans_le hx₁.1))
    have hB : 0 < B := norm_pos_iff.2 (hr0 x₂ (hs'.trans_le hx₂.1))
    -- the bound for the image
    set ω := min (1 / 2) (min ε η / (2 * B)) with hω
    have hω0 : 0 < ω := lt_min (by norm_num) (div_pos (lt_min hε hη) (by positivity))
    have hωB : B * ω < min ε η := by
      have h1 : B * ω ≤ B * (min ε η / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          hB.le
      have h2 : B * (min ε η / (2 * B)) = min ε η / 2 := by field_simp
      linarith [lt_min hε hη]
    have hδ : 0 < η ^ 2 * ω / 2 := by positivity
    have hnear := ih (2 * θ) (2 * s) (2 * s') (2 * T₁) (η ^ 2 * ω / 2) (by linarith) (by linarith)
        hδ h.map (by rw [pow_succ] at hG; linarith)
    filter_upwards [hnear, near_top hY (s' := t₁) (T := t₁) θ hGt hη, ball_mem_nhds c₀ hδ]
        with c hc hct hcb
    obtain ⟨hD, hc1⟩ := hc
    obtain ⟨hGc, hc2⟩ := hct
    have hG0' := Gr_nonneg c 0
    have hs0 : 0 ≤ s' := hs.trans hs'.le
    have hD' := hD.ray (by linarith)
    -- the quotient of the images
    let H : ℝ → ℂ := fun t => dyr Y c (2 * θ) (2 * t) - c
    let q : ℝ → ℂ := fun t => H t / r₀ t ^ 2
    have hq : ∀ t ∈ Ioc s' T₁, ‖q t - 1‖ < ω := fun t ht => by
      have hts : s < t := hs'.trans ht.1
      have e : r₀ t ^ 2 = dyr Y c₀ (2 * θ) (2 * t) - c₀ := by
        rw [← dyr_step h hs hts]; change _ = r₀ t ^ 2 + c₀ - c₀; ring
      have h0 : r₀ t ^ 2 ≠ 0 := pow_ne_zero 2 (hr0 t hts)
      have h1 : q t - 1 = (H t - r₀ t ^ 2) / r₀ t ^ 2 := by simp only [q]; rw [sub_div (H t),
          div_self h0]
      have h2 : H t - r₀ t ^ 2 = (dyr Y c (2 * θ) (2 * t) - dyr Y c₀ (2 * θ) (2 * t)) - (c - c₀)
          := by rw [e]; simp only [H]; ring
      have h3 := norm_sub_le (dyr Y c (2 * θ) (2 * t) - dyr Y c₀ (2 * θ) (2 * t)) (c - c₀)
      have h4 := hc1 (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h5 := mem_ball_iff_norm.1 hcb
      have h6 : η ≤ ‖r₀ t‖ := hmin ⟨ht.1.le, ht.2⟩
      rw [h1, norm_div, norm_pow, h2, div_lt_iff₀ (pow_pos (norm_pos_iff.2 (hr0 t hts)) 2)]
      calc _ < η ^ 2 * ω := by linarith
        _ ≤ ω * ‖r₀ t‖ ^ 2 := by rw [mul_comm]; gcongr
    have hω1 : ω < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hq1 : ∀ t ∈ Ioc s' T₁, ‖q t - 1‖ < 1 := fun t ht => (hq t ht).trans hω1
    let r : ℝ → ℂ := fun t => r₀ t * rt (q t)
    have hrsq : ∀ t ∈ Ioc s' T₁, r t ^ 2 = H t := fun t ht => by
      have h0 : r₀ t ^ 2 ≠ 0 := pow_ne_zero 2 (hr0 t (hs'.trans ht.1))
      simp only [r]; rw [mul_pow, rt_sq (hq1 t ht)]; exact mul_div_cancel₀ _ h0
    have hrn : ∀ t ∈ Ioc s' T₁, ‖r t - r₀ t‖ < min ε η := fun t ht => by
      have h1 : r t - r₀ t = r₀ t * (rt (q t) - 1) := by simp only [r]; ring
      have h2 : ‖r₀ t‖ ≤ B := hmax ⟨ht.1.le, ht.2⟩
      rw [h1, norm_mul]
      calc _ ≤ B * ω := mul_le_mul h2 ((rt_near (hq1 t ht)).trans (hq t
          ht).le) (norm_nonneg _) hB.le
        _ < _ := hωB
    have hrne : ∀ t ∈ Ioc s' T₁, r t ≠ 0 := fun t ht => mul_ne_zero (hr0 t (hs'.trans ht.1))
        (exp_ne_zero _)
    have hrf : ∀ t ∈ Ioc s' T₁, f c (r t) = dyr Y c (2 * θ) (2 * t) := fun t ht => by
      change r t ^ 2 + c = _
      rw [hrsq t ht]; simp only [H]; ring
    have hrc : ContinuousOn r (Ioo s' T₁) := fun t ht => by
      have hts : s < t := hs'.trans ht.1
      have h1 : ContinuousAt r₀ t := hR.cont.continuousAt (Ioi_mem_nhds hts)
      have h2 : ContinuousAt (fun t : ℝ => dyr Y c (2 * θ) (2 * t)) t :=
        ContinuousAt.comp (g := dyr Y c (2 * θ)) (f := fun t : ℝ => 2 * t) (hD'.cont.continuousAt
            (Ioi_mem_nhds (by linarith [ht.1]))) (by fun_prop)
      have h3 : ContinuousAt q t := (h2.sub continuousAt_const).div (h1.pow 2) (pow_ne_zero 2 (hr0
          t hts))
      exact (h1.mul (ContinuousAt.comp (g := rt) (f := q) (rt_cont (hq1 t ⟨ht.1, ht.2.le⟩))
          h3)).continuousWithinAt
    -- above the critical point it is the ray
    have htop : EqOn r (top Y c θ) (Ioo (max s' (Gr c 0)) T₁) := by
      have hf : ∀ t ∈ Ioo (max s' (Gr c 0)) T₁, f c (r t) = f c (top Y c θ t) := fun t ht => by
        have h1 : Gr c 0 < t := (le_max_right _ _).trans_lt ht.1
        have h2 := top_iter hY (θ := θ) h1 1
        rw [Function.iterate_one, pow_one] at h2
        rw [hrf t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.le⟩, dyr_top hY (by linarith), h2]
      have hm : t₁ ∈ Ioo (max s' (Gr c 0)) T₁ := ⟨max_lt hst hGc, htT⟩
      refine lift_unique (c := c) isPreconnected_Ioo (hrc.mono fun t ht => ⟨(le_max_left _
          _).trans_lt ht.1, ht.2⟩)
        ((top_contOn hY c θ).mono fun t ht => (le_max_right _ _).trans_lt ht.1) (fun t ht => ⟨1,
            fun i hi => ?_, ?_⟩) hm ?_
      · obtain rfl : i = 0 := by omega
        exact hrne t ⟨(le_max_left _ _).trans_lt ht.1, ht.2.le⟩
      · filter_upwards [self_mem_nhdsWithin] with u hu using hf u hu
      · rcases f_eq_iff.1 (hf t₁ hm) with h1 | h1
        · exact h1
        · exfalso
          have h2 := hrn t₁ ⟨hst, htT.le⟩
          have h3 := hc2 t₁ ⟨le_rfl, le_rfl⟩
          rw [← dyr_top hY hGt] at h3
          have h4 : η ≤ ‖r₀ t₁‖ := hmin ⟨hst.le, htT.le⟩
          have h5 : (2 : ℂ) * r₀ t₁ = -((r t₁ - r₀ t₁) + (top Y c θ t₁ - r₀ t₁)) := by rw [h1]; ring
          have h6 := congrArg norm h5
          rw [norm_neg, norm_mul, Complex.norm_ofNat] at h6
          have h7 := norm_add_le (r t₁ - r₀ t₁) (top Y c θ t₁ - r₀ t₁)
          linarith [min_le_right ε η]
    let r' : ℝ → ℂ := fun t => if t < T₁ then r t else top Y c θ t
    have e1 : ∀ t, t < T₁ → r' t = r t := fun t ht => ite_eq_left ht
    have e2 : ∀ t, s' < t → Gr c 0 < t → r' t = top Y c θ t := fun t h1 h2 => by
      by_cases h3 : t < T₁
      · rw [e1 t h3]; exact htop ⟨max_lt h1 h2, h3⟩
      · exact ite_eq_right h3
    have hray : DRay Y c θ s' r' := by
      refine ⟨fun t ht => ContinuousAt.continuousWithinAt ?_, fun t ht k hk => ?_, fun t ht k => ?_⟩
      · by_cases h3 : t < T₁
        · refine (hrc.continuousAt (Ioo_mem_nhds ht h3)).congr ?_
          filter_upwards [Iio_mem_nhds h3] with u hu using (e1 u hu).symm
        · have h4 : t₁ < t := htT.trans_le (not_lt.1 h3)
          refine ((top_contOn hY c θ).continuousAt (Ioi_mem_nhds (hGc.trans h4))).congr ?_
          filter_upwards [Ioi_mem_nhds h4] with u hu using (e2 u (hst.trans hu) (hGc.trans hu)).symm
      · by_cases h3 : Gr c 0 < t
        · rw [e2 t ht h3]; exact top_iter hY h3 k
        · have h4 : t < T₁ := (not_lt.1 h3).trans_lt (hGc.trans htT)
          cases k with
          | zero => exact absurd (by simpa using hk) h3
          | succ k =>
            rw [e1 t h4, Function.iterate_succ_apply, hrf t ⟨ht, h4.le⟩, hD'.dyn (2 * t)
                (by linarith [show s' < t from ht]) k (by rw [← mul_assoc, ← pow_succ]; exact hk)]
            congr 1 <;> (rw [pow_succ]; ring)
      · by_cases h3 : t < T₁
        · rw [e1 t h3]
          cases k with
          | zero => exact hrne t ⟨ht, h3.le⟩
          | succ k => rw [Function.iterate_succ_apply, hrf t ⟨ht, h3.le⟩]; exact hD'.ne _ (by
              linarith [show s' < t from ht]) k
        · have h4 : t₁ < t := htT.trans_le (not_lt.1 h3)
          rw [e2 t ht (hGc.trans h4)]; exact top_ne hY (hGc.trans h4) k
    refine ⟨⟨r', hray⟩, fun t ht => ?_⟩
    rw [hray.eq hs0 ht.1, e1 t (ht.2.trans_lt hTT)]
    exact (hrn t ⟨ht.1, ht.2.trans hTT.le⟩).trans_le (min_le_left _ _)

/--
**Rays depend continuously on the parameter**, as far as they exist, for all near parameters, in
`M` or not.
-/
theorem near (h : Def Y c₀ θ s) (hs : 0 ≤ s) {s' ε : ℝ} (hs' : s < s') (T : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 c₀, Def Y c θ s' ∧ ∀ t ∈ Icc s' T, ‖dyr Y c θ t - dyr Y c₀ θ t‖ < ε :=
  by
  obtain ⟨m, hm⟩ := exists_pow (show 0 < (s + s') / 2 by linarith) (Gr c₀ 0)
  filter_upwards [near_aux hY m θ s ((s + s') / 2) T ε hs (by linarith) hε h hm] with c hc
  exact ⟨hc.1.mono (by linarith), fun t ht => hc.2 t ⟨by linarith [ht.1], ht.2⟩⟩

/-- **The ray point is continuous in parameter and potential together.** -/
theorem dyr_joint (h : Def Y c₀ θ s) (hs : 0 ≤ s) (ht : s < t) :
    ContinuousAt (fun p : ℂ × ℝ => dyr Y p.1 θ p.2) (c₀, t) :=
  by
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have h1 := near hY h hs (s' := (s + t) / 2) (by linarith) (t + 1) (half_pos hε)
  have h2 : ContinuousAt (dyr Y c₀ θ) t := (h.ray hs).cont.continuousAt (Ioi_mem_nhds ht)
  have h3 := (Metric.continuousAt_iff'.1 h2) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk
      (h3.and (Ioo_mem_nhds (show (s + t) / 2 < t by linarith) (lt_add_one t)))] with
    p hp
  have h4 := hp.1.2 p.2 ⟨hp.2.2.1.le, hp.2.2.2.le⟩
  have h5 := hp.2.1
  rw [dist_eq_norm] at h5 ⊢
  have h6 := norm_add_le (dyr Y p.1 θ p.2 - dyr Y c₀ θ p.2) (dyr Y c₀ θ p.2 - dyr Y c₀ θ t)
  rw [sub_add_sub_cancel] at h6
  linarith

/-! ## 3. Continuation by a lift -/

/--
**A ray is continued by a lift of its image.** The ray of angle `θ` exists down to `σ`, that of
angle `2^N θ` down to `2^N a`, and `q` is a lift of the latter under `f_c^N` on the potentials in
`(a, b)`, `a ≤ σ < b`, that agrees with the
ray above `σ` and does not meet `0` before the time `N`. Then the ray of angle `θ` exists down to
`a`, and is `q` there.
-/
theorem extend {N : ℕ} {a b σ : ℝ} {q : ℝ → ℂ} (ha : 0 ≤ a) (haσ : a ≤ σ) (hσb : σ < b)
    (h : Def Y c θ σ) (h' : Def Y c (2 ^ N * θ) (2 ^ N * a)) (hq : ContinuousOn q (Ioo a b))
    (hf : ∀ t ∈ Ioo a b, (f c)^[N] (q t) = dyr Y c (2 ^ N * θ) (2 ^ N * t))
    (h0 : ∀ t ∈ Ioo a b, ∀ k < N, (f c)^[k] (q t) ≠ 0)
    (he : ∀ t ∈ Ioo σ b, q t = dyr Y c θ t) :
    Def Y c θ a ∧ ∀ t ∈ Ioo a b, dyr Y c θ t = q t :=
  by
  have hR := h.ray (ha.trans haσ)
  have hR' := h'.ray (by positivity)
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hdown :
    ∀ t ∈ Ioo a b,
      ∀ k < N, Gr c 0 < 2 ^ k * t → (f c)^[k] (q t) = top Y c (2 ^ k * θ) (2 ^ k * t) :=
    fun t ht k hk hG => by
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have hS : ∀ u ∈ Ioo (max a (Gr c 0 / 2 ^ k)) b, u ∈ Ioo a b ∧ Gr c 0 < 2 ^ k * u :=
      fun u hu => by
      refine ⟨⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩, ?_⟩
      have := (le_max_right a (Gr c 0 / 2 ^ k)).trans_lt hu.1
      rw [div_lt_iff₀ hk0] at this; linarith
    have ht' : t ∈ Ioo (max a (Gr c 0 / 2 ^ k)) b :=
      ⟨max_lt ht.1 (by rw [div_lt_iff₀ hk0]; linarith), ht.2⟩
    obtain ⟨x, hx1, hx2⟩ :=
      exists_between (max_lt hσb (ht'.1.trans ht'.2) : max σ (max a (Gr c 0 / 2 ^ k)) < b)
    have hx3 := (le_max_left σ (max a (Gr c 0 / 2 ^ k))).trans_lt hx1
    have hx : x ∈ Ioo (max a (Gr c 0 / 2 ^ k)) b := ⟨(le_max_right _ _).trans_lt hx1, hx2⟩
    have hc1 :
      ContinuousOn (fun u : ℝ => top Y c (2 ^ k * θ) (2 ^ k * u))
        (Ioo (max a (Gr c 0 / 2 ^ k)) b) :=
      (top_contOn hY c _).comp (by fun_prop) fun u hu => (hS u hu).2
    refine
      lift_unique (c := c) (p := fun u => (f c)^[k] (q u)) isPreconnected_Ioo
        (((f_cont c).iterate k).comp_continuousOn (hq.mono fun u hu => (hS u hu).1)) hc1
        (fun u hu => ⟨N - k, fun i hi => ?_, ?_⟩) hx ?_ ht'
    · rw [← Function.iterate_add_apply]; exact h0 u (hS u hu).1 _ (by omega)
    · filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨h1, h2⟩ := hS v hv
      have h3 : (2 : ℝ) ^ (N - k) * 2 ^ k = 2 ^ N := by rw [← pow_add]; congr 1; omega
      have h4 : Gr c 0 < 2 ^ N * v :=
        h2.trans_le
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk.le)
            (ha.trans h1.1.le))
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le, hf v h1, dyr_top hY h4,
        top_iter hY h2, ← mul_assoc, ← mul_assoc, h3]
    · rw [he x ⟨hx3, hx2⟩]; exact hR.dyn x hx3 k (hS x hx).2
  have hup :
    ∀ t ∈ Ioo a b,
      ∀ k, N ≤ k → (f c)^[k] (q t) = (f c)^[k - N] (dyr Y c (2 ^ N * θ) (2 ^ N * t)) :=
    fun t ht k hk => by rw [← hf t ht, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  let r : ℝ → ℂ := fun t => if t < b then q t else dyr Y c θ t
  have e1 : ∀ t, t < b → r t = q t := fun t ht => ite_eq_left ht
  have e2 : ∀ t, σ < t → r t = dyr Y c θ t := fun t ht =>
    by
    by_cases h3 : t < b
    · rw [e1 t h3]; exact he t ⟨ht, h3⟩
    · exact ite_eq_right h3
  have hray : DRay Y c θ a r :=
    by
    refine
      ⟨fun t ht => ContinuousAt.continuousWithinAt ?_, fun t ht k hk => ?_, fun t ht k =>
        ?_⟩
    · by_cases h3 : t < b
      · refine (hq.continuousAt (Ioo_mem_nhds ht h3)).congr ?_
        filter_upwards [Iio_mem_nhds h3] with u hu using (e1 u hu).symm
      · have h4 : σ < t := hσb.trans_le (not_lt.1 h3)
        refine (hR.cont.continuousAt (Ioi_mem_nhds h4)).congr ?_
        filter_upwards [Ioi_mem_nhds h4] with u hu using (e2 u hu).symm
    · by_cases h3 : t < b
      · rw [e1 t h3]
        by_cases h4 : k < N
        · exact hdown t ⟨ht, h3⟩ k h4 hk
        · have h5 : (2 : ℝ) ^ (k - N) * 2 ^ N = 2 ^ k := by rw [← pow_add]; congr 1; omega
          rw [hup t ⟨ht, h3⟩ k (not_lt.1 h4),
            hR'.dyn _ (mul_lt_mul_of_pos_left ht h2N) _ (by rwa [← mul_assoc, h5]), ←
            mul_assoc, ← mul_assoc, h5]
      · have h4 : σ < t := hσb.trans_le (not_lt.1 h3)
        rw [e2 t h4]; exact hR.dyn t h4 k hk
    · by_cases h3 : t < b
      · rw [e1 t h3]
        by_cases h4 : k < N
        · exact h0 t ⟨ht, h3⟩ k h4
        · rw [hup t ⟨ht, h3⟩ k (not_lt.1 h4)];
          exact hR'.ne _ (mul_lt_mul_of_pos_left ht h2N) _
      · have h4 : σ < t := hσb.trans_le (not_lt.1 h3)
        rw [e2 t h4]; exact hR.ne t h4 k
  exact ⟨⟨r, hray⟩, fun t ht => by rw [hray.eq ha ht.1, e1 t ht.2]⟩

end

end MLC.DynR
