/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Schwarz
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # Schwarz-Pick, Julia and Harnack in the unit disk

The inequalities use norms. `E u = (1 + |u|) / (1 - |u|)` is the exponential of the
hyperbolic distance from `0` to `u` in curvature `-1`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Pick

/-- `|1 - ā z|² = |z - a|² + (1 - |z|²)(1 - |a|²)` -/
lemma sq_one_sub (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 = ‖z - a‖ ^ 2 + (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, one_re, one_im];
  ring

/-- the automorphism of the disk that takes `a` to `0` -/
noncomputable def φ (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

lemma pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]

lemma den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 := sq_one_sub a z
  rw [h, norm_zero] at h1
  nlinarith [mul_pos (pos hz) (pos ha), sq_nonneg ‖z - a‖]

lemma φ_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖φ a z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 :=
  by
  have h := norm_pos_iff.2 (den_ne ha hz)
  rw [φ, norm_div, div_pow, eq_div_iff (by positivity), sub_mul,
    div_mul_cancel₀ _ (by positivity), sq_one_sub];
  ring

lemma φ_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖φ a z‖ < 1 :=
  by
  have h := norm_pos_iff.2 (den_ne ha hz)
  have h1 := φ_sq ha hz
  have h2 : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 :=
    div_pos (mul_pos (pos hz) (pos ha)) (by positivity)
  nlinarith [norm_nonneg (φ a z)]

lemma φ_diff {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (φ a) (ball 0 1) :=
  by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => z - a) (ball 0 1) :=
    differentiableOn_id.sub_const a
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 - conj a * z) (ball 0 1) :=
    (differentiableOn_id.const_mul (conj a)).const_sub 1
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, (fun z : ℂ => 1 - conj a * z) z ≠ 0 := fun z hz =>
    den_ne ha (mem_ball_zero_iff.1 hz)
  exact h1.div h2 h3

lemma φ_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : φ (-a) (φ a z) = z := by
  have h := den_ne ha hz
  have h1 : (1 : ℂ) - conj a * a ≠ 0 := den_ne ha ha
  have h2 : (1 : ℂ) - conj (-a) * φ a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, map_neg]; field_simp; ring
  rw [show φ (-a) (φ a z) = (φ a z - -a) / (1 - conj (-a) * φ a z) from rfl, h2]
  have h3 : φ a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [φ, sub_neg_eq_add, div_add' _ _ _ h]; congr 1; ring
  rw [h3, div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ h1]

/-- Schwarz-Pick, pseudo-hyperbolic form -/
theorem φ_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖φ (f v) (f u)‖ ≤ ‖φ v u‖ :=
  by
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  set g := fun w => φ (f v) (f (φ (-v) w)) with hg
  have h0 : φ (-v) 0 = v := by simp [φ]
  have hg0 : g 0 = 0 := by simp only [hg, h0]; simp [φ]
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (φ_diff (hm v hv)).comp
      (hf.comp (φ_diff hv') fun w hw => by simpa using φ_lt hv' (by simpa using hw))
      fun w hw => by simpa using hm _ (φ_lt hv' (by simpa using hw))
  have hmaps : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun w hw => by
    rw [hg0, mem_closedBall_zero_iff];
    exact (φ_lt (hm v hv) (hm _ (φ_lt hv' (by simpa using hw)))).le
  have h1 :=
    dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps (z := φ v u) (by simpa using φ_lt hv hu)
  rw [hg0, dist_zero_right, dist_zero_right, div_one, one_mul] at h1
  simpa only [hg, φ_neg hv hu] using h1

/-- Schwarz-Pick -/
theorem pick {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖f u - f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤
      ‖u - v‖ ^ 2 * ((1 - ‖f u‖ ^ 2) * (1 - ‖f v‖ ^ 2)) :=
  by
  have h1 := φ_le hf hm hu hv
  have h2 : ‖φ (f v) (f u)‖ ^ 2 ≤ ‖φ v u‖ ^ 2 := by gcongr
  rw [φ, φ, norm_div, norm_div, div_pow, div_pow,
    div_le_div_iff₀ (by have := norm_pos_iff.2 (den_ne (hm v hv) (hm u hu)); positivity)
      (by have := norm_pos_iff.2 (den_ne hv hu); positivity),
    sq_one_sub, sq_one_sub] at h2
  nlinarith

/-- Schwarz-Pick for maps into the closed disk -/
theorem pick' {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖f u - f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤
      ‖u - v‖ ^ 2 * ((1 - ‖f u‖ ^ 2) * (1 - ‖f v‖ ^ 2)) :=
  by
  have key :
    ∀ s : ℝ,
      0 < s →
        s < 1 →
          ‖s * f u - s * f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤
            ‖u - v‖ ^ 2 * ((1 - ‖(s : ℂ) * f u‖ ^ 2) * (1 - ‖(s : ℂ) * f v‖ ^ 2)) :=
    fun s h0 h1 =>
    pick (f := fun z => s * f z) (hf.const_mul _)
      (fun z hz => by
        rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
        exact (mul_le_of_le_one_right h0.le (hm z hz)).trans_lt h1)
      hu hv
  have hl :
    Tendsto (fun s : ℝ => ‖s * f u - s * f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)))
      (𝓝[<] 1) (𝓝 (‖f u - f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)))) :=
    by
    have :
      Continuous fun s : ℝ => ‖s * f u - s * f v‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) :=
      by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hr :
    Tendsto
      (fun s : ℝ => ‖u - v‖ ^ 2 * ((1 - ‖(s : ℂ) * f u‖ ^ 2) * (1 - ‖(s : ℂ) * f v‖ ^ 2)))
      (𝓝[<] 1) (𝓝 (‖u - v‖ ^ 2 * ((1 - ‖f u‖ ^ 2) * (1 - ‖f v‖ ^ 2)))) :=
    by
    have :
      Continuous fun s : ℝ =>
        ‖u - v‖ ^ 2 * ((1 - ‖(s : ℂ) * f u‖ ^ 2) * (1 - ‖(s : ℂ) * f v‖ ^ 2)) :=
      by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs using
    key s hs.1 hs.2

/-- a map into the closed disk that takes one value inside stays inside -/
lemma lt_of_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ 1) {v : ℂ} (hv : ‖v‖ < 1) (h : ‖f v‖ < 1) {u : ℂ}
    (hu : ‖u‖ < 1) : ‖f u‖ < 1 :=
  by
  refine lt_of_le_of_ne (hm u hu) fun h1 => ?_
  have h2 := pick' hf hm hu hv
  rw [h1] at h2
  have h3 : ‖f u - f v‖ ^ 2 ≤ 0 :=
    by
    have := mul_pos (pos hu) (pos hv)
    by_contra! h4; nlinarith [mul_pos h4 this]
  have h4 : f u = f v :=
    by
    have : ‖f u - f v‖ = 0 := by nlinarith [norm_nonneg (f u - f v)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  rw [← h4, h1] at h; exact lt_irrefl _ h

/-! ## Boundary versions -/

/-- `f` has the radial limit `η'` and the angular derivative `β` at `η` -/
structure Radial (f : ℂ → ℂ) (η η' : ℂ) (β : ℝ) : Prop where
  lim : Tendsto (fun s : ℝ => f (s * η)) (𝓝[<] 1) (𝓝 η')
  der : Tendsto (fun s : ℝ => (1 - ‖f (s * η)‖) / (1 - s)) (𝓝[<] 1) (𝓝 β)

lemma Radial.der2 {f : ℂ → ℂ} {η η' : ℂ} {β : ℝ} (h : Radial f η η' β) (h1 : ‖η'‖ = 1) :
    Tendsto (fun s : ℝ => (1 - ‖f (s * η)‖ ^ 2) / (1 - s)) (𝓝[<] 1) (𝓝 (2 * β)) := by
  have h2 := (h.lim.norm.const_add 1).mul h.der
  rw [h1, show (1 : ℝ) + 1 = 2 by norm_num] at h2
  exact h2.congr fun s => by ring

lemma one_add_lim : Tendsto (fun s : ℝ => (1 - s ^ 2) / (1 - s)) (𝓝[<] 1) (𝓝 2) := by
  have h : Tendsto (fun s : ℝ => 1 + s) (𝓝[<] 1) (𝓝 2) := by
    have : Continuous fun s : ℝ => 1 + s := by fun_prop
    have h2 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h2
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : (1 : ℝ) - s ≠ 0 := by have : s < 1 := hs; linarith
  field_simp; ring

lemma ray {η : ℂ} (h : ‖η‖ = 1) {s : ℝ} (h0 : 0 < s) : ‖(s : ℂ) * η‖ = s := by
  rw [norm_mul, norm_real, h, mul_one, Real.norm_of_nonneg h0.le]

lemma ray_lim (η : ℂ) : Tendsto (fun s : ℝ => (s : ℂ) * η) (𝓝[<] 1) (𝓝 η) := by
  have : Continuous fun s : ℝ => (s : ℂ) * η := by fun_prop
  simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds

/-- **Julia's inequality**, (6.2) of [Jas26b] -/
theorem julia {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {η η' : ℂ} {β : ℝ} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (h : Radial f η η' β) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖η' - f u‖ ^ 2 * (1 - ‖u‖ ^ 2) ≤ β * ‖η - u‖ ^ 2 * (1 - ‖f u‖ ^ 2) :=
  by
  have hl :
    Tendsto (fun s : ℝ => ‖f u - f (s * η)‖ ^ 2 * ((1 - ‖u‖ ^ 2) * ((1 - s ^ 2) / (1 - s))))
      (𝓝[<] 1) (𝓝 (‖f u - η'‖ ^ 2 * ((1 - ‖u‖ ^ 2) * 2))) :=
    ((h.lim.const_sub _).norm.pow 2).mul (one_add_lim.const_mul _)
  have hr :
    Tendsto
      (fun s : ℝ => ‖u - s * η‖ ^ 2 * ((1 - ‖f u‖ ^ 2) * ((1 - ‖f (s * η)‖ ^ 2) / (1 - s))))
      (𝓝[<] 1) (𝓝 (‖u - η‖ ^ 2 * ((1 - ‖f u‖ ^ 2) * (2 * β)))) :=
    (((ray_lim η).const_sub _).norm.pow 2).mul ((h.der2 hη').const_mul _)
  have key :=
    le_of_tendsto_of_tendsto hl hr
      (by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
        have h1 := pick hf hm hu (v := s * η) (by rw [ray hη hs.1]; exact hs.2)
        rw [ray hη hs.1] at h1
        have h2 : 0 < 1 - s := by linarith [hs.2]
        have h3 := div_le_div_of_nonneg_right h1 h2.le
        calc
          _ = ‖f u - f (s * η)‖ ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - s ^ 2)) / (1 - s) := by ring
          _ ≤ _ := h3
          _ = _ := by ring)
  rw [norm_sub_rev η', norm_sub_rev η]; linarith

lemma aux (x p r q : ℝ) : x * (p / q * (r / q)) = x * (p * r) / (q * q) := by
  rw [div_mul_div_comm, ← mul_div_assoc]

/-- the boundary version of Schwarz-Pick at two points -/
theorem two_ends {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {η₁ η₂ η₁' η₂' : ℂ} {β₁ β₂ : ℝ} (h1 : ‖η₁‖ = 1)
    (h2 : ‖η₂‖ = 1) (h1' : ‖η₁'‖ = 1) (h2' : ‖η₂'‖ = 1) (r1 : Radial f η₁ η₁' β₁)
    (r2 : Radial f η₂ η₂' β₂) : ‖η₁' - η₂'‖ ^ 2 ≤ β₁ * β₂ * ‖η₁ - η₂‖ ^ 2 :=
  by
  have hl :
    Tendsto
      (fun s : ℝ =>
        ‖f (s * η₁) - f (s * η₂)‖ ^ 2 * (((1 - s ^ 2) / (1 - s)) * ((1 - s ^ 2) / (1 - s))))
      (𝓝[<] 1) (𝓝 (‖η₁' - η₂'‖ ^ 2 * (2 * 2))) :=
    ((r1.lim.sub r2.lim).norm.pow 2).mul (one_add_lim.mul one_add_lim)
  have hr :
    Tendsto
      (fun s : ℝ =>
        ‖s * η₁ - s * η₂‖ ^ 2 *
          (((1 - ‖f (s * η₁)‖ ^ 2) / (1 - s)) * ((1 - ‖f (s * η₂)‖ ^ 2) / (1 - s))))
      (𝓝[<] 1) (𝓝 (‖η₁ - η₂‖ ^ 2 * ((2 * β₁) * (2 * β₂)))) :=
    (((ray_lim η₁).sub (ray_lim η₂)).norm.pow 2).mul ((r1.der2 h1').mul (r2.der2 h2'))
  have key :=
    le_of_tendsto_of_tendsto hl hr
      (by
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
        have h3 :=
          pick hf hm (u := s * η₁) (v := s * η₂) (by rw [ray h1 hs.1]; exact hs.2)
            (by rw [ray h2 hs.1]; exact hs.2)
        rw [ray h1 hs.1, ray h2 hs.1] at h3
        have h4 : 0 < (1 - s) * (1 - s) :=
          by
          have : 0 < 1 - s := by linarith [hs.2]
          positivity
        have h5 := div_le_div_of_nonneg_right h3 h4.le
        calc
          _ =
              ‖f (s * η₁) - f (s * η₂)‖ ^ 2 * ((1 - s ^ 2) * (1 - s ^ 2)) /
                ((1 - s) * (1 - s)) :=
            aux _ _ _ _
          _ ≤ _ := h5
          _ = _ := (aux _ _ _ _).symm)
  linarith

/-- an angular derivative of a map fixing `0` is at least `1` -/
theorem one_le_der {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) (h0 : f 0 = 0) {η η' : ℂ} {β : ℝ} (hη : ‖η‖ = 1)
    (h : Radial f η η' β) : 1 ≤ β :=
  by
  refine ge_of_tendsto h.der ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have h1 : (s : ℂ) * η ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ray hη hs.1]
    exact hs.2
  have h2 :=
    Complex.norm_le_norm_of_mapsTo_ball hf
      (fun z hz => by simpa using (hm z (by simpa using hz)).le) h0 (z := s * η)
      (by rw [ray hη hs.1]; exact hs.2)
  rw [ray hη hs.1] at h2
  rw [le_div_iff₀ (by linarith [hs.2])]; linarith

/-! ## Comparison of defects and growth -/

/-- points at bounded hyperbolic distance have comparable defects -/
lemma defect_le {x y : ℂ} {T : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hT : 0 ≤ T)
    (h : ‖x - y‖ ^ 2 ≤ T * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) :
    1 - ‖x‖ ≤ (2 + 4 * T) * (1 - ‖y‖) :=
  by
  have h1 : (1 - ‖x‖) - (1 - ‖y‖) ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this; linarith
  set p := 1 - ‖x‖ with hp
  set q := 1 - ‖y‖ with hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have h2 : ‖x - y‖ ^ 2 ≤ 4 * T * (p * q) :=
    by
    refine h.trans ?_
    have e1 : 1 - ‖x‖ ^ 2 ≤ 2 * p := by nlinarith [norm_nonneg x]
    have e2 : 1 - ‖y‖ ^ 2 ≤ 2 * q := by nlinarith [norm_nonneg y]
    calc
      T * ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) ≤ T * ((2 * p) * (2 * q)) := by
        have := (pos hx).le; have := (pos hy).le; gcongr
      _ = _ := by ring
  by_contra! hc
  have h3 : 0 < p - q := by nlinarith [mul_nonneg hT hq0.le]
  have h4 : (p - q) ^ 2 ≤ 4 * T * (p * q) := le_trans (by gcongr) h2
  nlinarith [mul_pos hp0 hq0, mul_nonneg hT hq0.le]

/-- the exponential of the hyperbolic distance to the origin -/
noncomputable def E (u : ℂ) : ℝ := (1 + ‖u‖) / (1 - ‖u‖)

lemma E_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < E u := div_pos (by linarith [norm_nonneg u]) (by linarith)

lemma E_le_iff {u : ℂ} (hu : ‖u‖ < 1) {r : ℝ} (hr : r < 1) : E u ≤ (1 + r) / (1 - r) ↔ ‖u‖ ≤ r := by
  rw [E, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- the triangle inequality for `E` -/
lemma E_tri {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : E x ≤ E y * ((1 + ‖φ y x‖) / (1 - ‖φ y x‖)) :=
    by
  have hr1 := φ_lt hy hx
  set r := ‖φ y x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hy0 := norm_nonneg y
  have hx0 := norm_nonneg x
  -- `1 - |x|² ≥ (1 - |y|²)(1 - r²) / (1 + |y| r)²`
  have h1 : (1 - ‖y‖ ^ 2) * (1 - r ^ 2) ≤ (1 - ‖x‖ ^ 2) * (1 + ‖y‖ * r) ^ 2 := by
    have hy' : ‖-y‖ < 1 := by rwa [norm_neg]
    have h2 := φ_sq hy' hr1
    rw [φ_neg hy hx, norm_neg, map_neg, neg_mul, sub_neg_eq_add] at h2
    have h3 : 0 < ‖1 + conj y * φ y x‖ := by
      have := norm_pos_iff.2 (den_ne hy' hr1); rwa [map_neg, neg_mul, sub_neg_eq_add] at this
    have h4 : ‖1 + conj y * φ y x‖ ≤ 1 + ‖y‖ * r := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one, norm_mul, RCLike.norm_conj]
    rw [eq_div_iff (by positivity)] at h2
    have h5 : (1 - ‖x‖ ^ 2) * ‖1 + conj y * φ y x‖ ^ 2 ≤ (1 - ‖x‖ ^ 2) * (1 + ‖y‖ * r) ^ 2 := by
      have := (pos hx).le; gcongr
    rw [h2] at h5; linarith
  have h6 : ‖x‖ * (1 + ‖y‖ * r) ≤ ‖y‖ + r := by
    have h7 : (‖x‖ * (1 + ‖y‖ * r)) ^ 2 ≤ (‖y‖ + r) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h7 (by positivity)
  rw [E, E, div_mul_div_comm, div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
  nlinarith

/-- the growth of `f` along a ray is at most that of the identity -/
theorem E_ratio {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ < 1) {u : ℂ} {t : ℝ} (hu : ‖u‖ < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ 1) : E (f u) * E (t * u) ≤ E (f (t * u)) * E u :=
  by
  have hn : ‖(t : ℂ) * u‖ = t * ‖u‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht0]
  have hu0 := norm_nonneg u
  have htu : ‖(t : ℂ) * u‖ < 1 := by rw [hn]; nlinarith
  have h1 := E_tri (hm u hu) (hm _ htu)
  have h2 := φ_le hf hm hu htu
  have h3 : ‖φ (t * u) u‖ = (‖u‖ - t * ‖u‖) / (1 - t * ‖u‖ ^ 2) :=
    by
    have e1 : u - t * u = ((1 - t : ℝ) : ℂ) * u := by push_cast; ring
    have e2 : 1 - conj ((t : ℂ) * u) * u = ((1 - t * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, conj_ofReal, mul_assoc, ← normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq];
      push_cast; ring
    rw [φ, e1, e2, norm_div, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by nlinarith)]
    ring
  have hpos : 0 < 1 - t * ‖u‖ ^ 2 := by nlinarith
  have hr1 := φ_lt htu hu
  have hr2 := φ_lt (hm _ htu) (hm u hu)
  have h4 :
    (1 + ‖φ (f (t * u)) (f u)‖) / (1 - ‖φ (f (t * u)) (f u)‖) ≤
      (1 + ‖φ (t * u) u‖) / (1 - ‖φ (t * u) u‖) :=
    by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h5 : (1 + ‖φ (t * u) u‖) / (1 - ‖φ (t * u) u‖) * E (t * u) = E u :=
    by
    have e3 : 1 + ‖φ (t * u) u‖ = (1 + ‖u‖) * (1 - t * ‖u‖) / (1 - t * ‖u‖ ^ 2) := by
      rw [h3, one_add_div hpos.ne']; congr 1; ring
    have e4 : 1 - ‖φ (t * u) u‖ = (1 - ‖u‖) * (1 + t * ‖u‖) / (1 - t * ‖u‖ ^ 2) := by
      rw [h3, one_sub_div hpos.ne']; congr 1; ring
    have e5 : 1 - t * ‖u‖ ≠ 0 := by rw [hn] at htu; linarith
    have e6 : 1 + t * ‖u‖ ≠ 0 := by have := mul_nonneg ht0 hu0; linarith
    have e7 : 1 - ‖u‖ ≠ 0 := by linarith
    rw [e3, e4, E, E, hn, div_div_div_cancel_right₀ hpos.ne', div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero e7 e6) e5) e7]
    ring
  have h6 := (E_pos htu).le
  have h7 := (E_pos (hm _ htu)).le
  calc
    E (f u) * E (t * u) ≤
        E (f (t * u)) * ((1 + ‖φ (t * u) u‖) / (1 - ‖φ (t * u) u‖)) * E (t * u) :=
      by gcongr; exact h1.trans (by gcongr)
    _ = _ := by rw [mul_assoc, h5]

/-! ## Harnack -/

/-- Harnack's inequality for `Re h > 0`, with the pseudo-hyperbolic distance -/
theorem harnack {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) (hp : ∀ z : ℂ, ‖z‖ < 1 → 0 < (h
    z).re) {u v : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    (h u).re ≤ (h v).re * ((1 + ‖φ v u‖) / (1 - ‖φ v u‖)) ∧ ‖h u‖ ≤ ‖h v‖ * (2 / (1 - ‖φ v u‖)) :=
        by
  set b := h v
  have hb := hp v hv
  have hden : ∀ z : ℂ, 0 < z.re → z + conj b ≠ 0 := fun z hz h => by
    have := congrArg re h; simp at this; linarith
  set G := fun z => (h z - b) / (h z + conj b) with hG
  have hGlt : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1 := fun z hz => by
    have h1 := hp z hz
    rw [hG, norm_div, div_lt_one (norm_pos_iff.2 (hden _ h1))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [mul_pos h1 hb]
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (hd.sub_const _).div (hd.add_const _) fun z hz =>
      hden _ (hp z (by simpa using hz))
  have hG0 : G v = 0 := by simp [hG, b]
  have h1 := φ_le hGd hGlt hu hv
  rw [hG0] at h1
  have h2 : φ 0 (G u) = G u := by simp [φ]
  rw [h2] at h1
  have hr := φ_lt hv hu
  have hGu := hGlt u hu
  -- `h = (b + bBar G) / (1 - G)`
  have hne : (1 : ℂ) - G u ≠ 0 := fun h3 => by
    have h4 : ‖G u‖ = 1 := by rw [← sub_eq_zero.1 h3, norm_one]
    linarith
  have h3 : h u * (1 - G u) = b + conj b * G u := by
    have h4 := hden _ (hp u hu)
    simp only [hG]; field_simp; ring
  have h5 : 1 - ‖φ v u‖ ≤ ‖1 - G u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (G u); rw [norm_one] at this; linarith
  constructor
  · have h6 : (h u).re * ‖1 - G u‖ ^ 2 = b.re * (1 - ‖G u‖ ^ 2) := by
      have h7 : h u = (b + conj b * G u) / (1 - G u) := by rw [← h3, mul_div_cancel_right₀ _ hne]
      have h8 : (h u * (1 - G u) * conj (1 - G u)).re = (h u).re * ‖1 - G u‖ ^ 2 := by
        rw [mul_assoc, mul_conj, Complex.normSq_eq_norm_sq, re_mul_ofReal]
      rw [← h8, h3]
      simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im,
          conj_re, conj_im, one_re, one_im, map_sub, map_one]
      ring
    have h9 := norm_nonneg (G u)
    have h10 : 1 - ‖G u‖ ≤ ‖1 - G u‖ := by
      have := norm_sub_norm_le (1 : ℂ) (G u); rwa [norm_one] at this
    have h11 : (h u).re * (1 - ‖G u‖) ^ 2 ≤ b.re * (1 - ‖G u‖ ^ 2) := by
      rw [← h6]; have := (hp u hu).le; gcongr
    have h12 : (h u).re * (1 - ‖G u‖) ≤ b.re * (1 + ‖G u‖) := by
      have h13 : 0 < 1 - ‖G u‖ := by linarith
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have h14 := hp u hu
    calc (h u).re * (1 - ‖φ v u‖) ≤ (h u).re * (1 - ‖G u‖) := by gcongr
      _ ≤ b.re * (1 + ‖G u‖) := h12
      _ ≤ _ := by gcongr
  · have h6 := congrArg norm h3
    rw [norm_mul] at h6
    have h7 : ‖b + conj b * G u‖ ≤ ‖b‖ * 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg b]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    calc ‖h u‖ * (1 - ‖φ v u‖) ≤ ‖h u‖ * ‖1 - G u‖ := by gcongr
      _ ≤ _ := by rw [h6]; exact h7

/-- a bound for the pseudo-hyperbolic distance -/
lemma φ_bound {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T : ℝ} (hT : 0 ≤ T)
    (h : ‖u - v‖ ^ 2 ≤ T * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) : 1 / (2 * (1 + T)) ≤ 1 - ‖φ v u‖ := by
  have hP := mul_pos (pos hu) (pos hv)
  have h1 := φ_sq hv hu
  rw [sq_one_sub] at h1
  have h2 : 1 / (1 + T) ≤ 1 - ‖φ v u‖ ^ 2 := by
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 := φ_lt hv hu
  have h4 := norm_nonneg (φ v u)
  have h5 : 1 - ‖φ v u‖ ^ 2 ≤ 2 * (1 - ‖φ v u‖) := by nlinarith
  rw [show 1 / (2 * (1 + T)) = 1 / (1 + T) / 2 by field_simp]
  linarith

end MLC.Pick
