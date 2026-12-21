/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DeltaLower

/-!
# Lemma `LY-delta-lower-bound` for every real `δ`

`DeltaLower.lean` treats `δ > 0`. Here the cases `δ < 0` and `δ = 0` (paper: `b = 1 - aδ ≥ 1`,
the time path `τ(r) = bt + (1-b)tr` runs backwards or is constant).

* `inner_le_of`, `false_of_comparison`: the Davies–Gaffney/strong-continuity argument of the
  paper from any comparison `p_{ct}(z,x) ≤ p_t(z,y) exp(K₀ + κ d(x,y)²/(4t))`, `κ < 1`.
* `comparison_neg` (`δ < 0`): Lemma `Harnack-form` (`harnack_of_LY`) applied to the
  time-reversed function `τ ↦ log p_{T-τ}(z,·)` on `(0, T - t/2)`, which satisfies
  `Γ ≤ |δ| ∂_τ + (Λ + 2A/t)`; comparison between the times `(1+β)t` and `t`, `β = 2|δ|`.
* `comparison_zero` (`δ = 0`): Lemma `Harnack-form` applied to the time-independent function
  `τ ↦ log p_t(z,·)` with `δ' = 1/8`, `Λ' = Λ + A/t`, between `τ = t/4` and `τ = t/2`.
* `one_le_delta_real`: for `A, Λ ≥ 0` and any real `δ`, the kernel inequality for `0 < t < T`
  on a space with two points forces `δ ≥ 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

namespace ShortTimeKernel

variable (K : ShortTimeKernel X)
variable [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X]

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- The averaged inequality from a general comparison. -/
lemma inner_le_of {c κ K0 t ε : ℝ} (hc0 : 0 < c) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hcomp : ∀ z x y, K.p (c * t) z x ≤ K.p t z y * Real.exp (K0 + κ * dist x y ^ 2 / (4 * t)))
    {x₀ y₀ : X} (hε : 0 < ε) (h2ε : 2 * ε < dist x₀ y₀) :
    ∫ x in ball x₀ ε, ∫ z in ball x₀ ε, K.p (c * t) z x ∂K.μ ∂K.μ ≤
      (K.μ (ball x₀ ε)).toReal * Real.sqrt ((K.μ (ball x₀ ε)).toReal * (K.μ (ball y₀ ε)).toReal)
        / (K.μ (ball y₀ ε)).toReal *
      Real.exp (K0 + κ * (dist x₀ y₀ + 2 * ε) ^ 2 / (4 * t)
        + -(dist x₀ y₀ - 2 * ε) ^ 2 / (4 * t)) := by
  set D := dist x₀ y₀
  set E := ball x₀ ε
  set F := ball y₀ ε
  have hEm : MeasurableSet E := measurableSet_ball
  have hFm : MeasurableSet F := measurableSet_ball
  have hEf : K.μ E < ⊤ := K.measure_ball_lt_top x₀ ε
  have hFf : K.μ F < ⊤ := K.measure_ball_lt_top y₀ ε
  have := K.isOpenPosMeasure
  have hE0 : 0 < (K.μ E).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ x₀ hε).ne' hEf.ne
  have hF0 : 0 < (K.μ F).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ y₀ hε).ne' hFf.ne
  set Gap := K0 + κ * (D + 2 * ε) ^ 2 / (4 * t)
  set M := Real.exp Gap
  have hM : 0 < M := Real.exp_pos _
  have hct : 0 < c * t := mul_pos hc0 ht
  have hdEF : ∀ x ∈ E, ∀ y ∈ F, dist x y ≤ D + 2 * ε := by
    intro x hx y hy
    have := dist_triangle4 x x₀ y₀ y
    rw [mem_ball] at hx hy
    rw [dist_comm] at hy
    linarith
  have hsep : ∀ z ∈ E, ∀ w ∈ F, D - 2 * ε ≤ dist z w := by
    intro z hz w hw
    have := dist_triangle4 x₀ z w y₀
    rw [mem_ball] at hz hw
    rw [dist_comm] at hz
    linarith
  have hint : ∀ y, IntegrableOn (fun z => K.p t z y) E K.μ := by
    intro y
    have : (fun z => K.p t z y) = K.p t y := funext fun z => K.symm t z y
    rw [this]; exact (K.integrable t ht y).integrableOn
  have hin : ∀ y ∈ F, ∀ x ∈ E,
      ∫ z in E, K.p (c * t) z x ∂K.μ ≤ M * ∫ z in E, K.p t z y ∂K.μ := by
    intro y hy x hx
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => (K.pos _ hct z x).le)
      ((hint y).const_mul M) (Eventually.of_forall fun z => ?_)
    have h1 := hcomp z x y
    have hd2 : dist x y ^ 2 ≤ (D + 2 * ε) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hdEF x hx y hy) 2
    have h2 : K0 + κ * dist x y ^ 2 / (4 * t) ≤ Gap := by
      have : κ * dist x y ^ 2 / (4 * t) ≤ κ * (D + 2 * ε) ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hκ) (by positivity)
      simp only [Gap]; linarith
    have h3 : Real.exp (K0 + κ * dist x y ^ 2 / (4 * t)) ≤ M := Real.exp_le_exp.mpr h2
    have h4 := mul_le_mul_of_nonneg_left h3 (K.pos t ht z y).le
    change K.p (c * t) z x ≤ M * K.p t z y
    linarith
  set I1 := ∫ x in E, ∫ z in E, K.p (c * t) z x ∂K.μ ∂K.μ
  have hout : ∀ y ∈ F, I1 ≤ (K.μ E).toReal * (M * ∫ z in E, K.p t z y ∂K.μ) := by
    intro y hy
    have hc : IntegrableOn (fun _ : X => M * ∫ z in E, K.p t z y ∂K.μ) E K.μ :=
      integrableOn_const hEf.ne
    calc I1 ≤ ∫ _ in E, M * ∫ z in E, K.p t z y ∂K.μ ∂K.μ :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun x => setIntegral_nonneg hEm fun z _ => (K.pos _ hct z x).le)
            hc ((ae_restrict_iff' hEm).mpr (Eventually.of_forall fun x hx => hin y hy x hx))
      _ = (K.μ E).toReal * (M * ∫ z in E, K.p t z y ∂K.μ) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hpos : 0 < (K.μ E).toReal * M := mul_pos hE0 hM
  have hDG := K.davies_gaffney_avg E F hEm hFm hEf hFf t ht (D - 2 * ε) (by linarith) hsep
    (I1 / ((K.μ E).toReal * M)) (fun w hw => by
      rw [div_le_iff₀ hpos]
      have := hout w hw
      linarith)
  set S := Real.sqrt ((K.μ E).toReal * (K.μ F).toReal)
  have hMe : M * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t)) =
      Real.exp (Gap + -(D - 2 * ε) ^ 2 / (4 * t)) := by
    rw [Real.exp_add]
  rw [← hMe]
  calc I1 = I1 / ((K.μ E).toReal * M) * (K.μ F).toReal * ((K.μ E).toReal * M / (K.μ F).toReal) := by
        field_simp
    _ ≤ S * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t)) * ((K.μ E).toReal * M / (K.μ F).toReal) :=
        mul_le_mul_of_nonneg_right hDG (by positivity)
    _ = (K.μ E).toReal * S / (K.μ F).toReal * (M * Real.exp (-(D - 2 * ε) ^ 2 / (4 * t))) := by
        ring

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- The end of the paper's proof: a comparison with `κ < 1` for small times is impossible on a
space with two points. -/
theorem false_of_comparison {c κ K0 T : ℝ} (hc0 : 0 < c) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hT : 0 < T)
    (hcomp : ∀ t, 0 < t → t < T → ∀ z x y,
      K.p (c * t) z x ≤ K.p t z y * Real.exp (K0 + κ * dist x y ^ 2 / (4 * t)))
    {x₀ y₀ : X} (hxy : x₀ ≠ y₀) : False := by
  set D := dist x₀ y₀ with hD_def
  have hD : 0 < D := dist_pos.mpr hxy
  obtain ⟨ε, hε, h2ε, hkey⟩ := exists_eps hκ0 hκ1 hD
  set E := ball x₀ ε
  set F := ball y₀ ε
  have hEm : MeasurableSet E := measurableSet_ball
  have hEf : K.μ E < ⊤ := K.measure_ball_lt_top x₀ ε
  have := K.isOpenPosMeasure
  have hE0 : 0 < (K.μ E).toReal := ENNReal.toReal_pos (measure_ball_pos K.μ x₀ hε).ne' hEf.ne
  set Cst := (K.μ E).toReal * Real.sqrt ((K.μ E).toReal * (K.μ F).toReal) / (K.μ F).toReal
  set β := ((D - 2 * ε) ^ 2 - κ * (D + 2 * ε) ^ 2) / 4
  have hβ : 0 < β := by simp only [β]; linarith
  have hG : ∀ t, 0 < t → K0 + κ * (D + 2 * ε) ^ 2 / (4 * t) + -(D - 2 * ε) ^ 2 / (4 * t)
      = K0 + -(β * t⁻¹) := by
    intro t ht
    simp only [β]
    field_simp
    ring
  have hR : Tendsto (fun t : ℝ => Cst * Real.exp (K0 + -(β * t⁻¹))) (𝓝[>] 0)
      (𝓝 (Cst * 0)) := by
    have hinv : Tendsto (fun t : ℝ => -(β * t⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hβ)
    exact ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := K0)).add_atBot hinv))).const_mul Cst
  rw [mul_zero] at hR
  have hct : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      mul_pos hc0 ht⟩
    have hc : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rwa [mul_zero] at h2
    exact hc.mono_left nhdsWithin_le_nhds
  have hI := (K.inner_tendsto E hEm hEf).comp hct
  have hhalf : 0 < (K.μ E).toReal / 2 := by positivity
  have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), (K.μ E).toReal / 2 <
      ∫ x in E, ∫ z in E, K.p (c * t) z x ∂K.μ ∂K.μ :=
    hI.eventually (lt_mem_nhds (half_lt_self hE0))
  have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), Cst * Real.exp (K0 + -(β * t⁻¹)) <
      (K.μ E).toReal / 2 := hR.eventually (gt_mem_nhds hhalf)
  have e3 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < T := nhdsWithin_le_nhds (gt_mem_nhds hT)
  have e4 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have hle := K.inner_le_of hc0 hκ0 h4 (hcomp t h4 h3) hε h2ε
  rw [hG t h4] at hle
  linarith

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- (LY-delta-comparison) for `δ < 0`: `p_{(1+β)t}(z,x) ≤ p_t(z,y) e^{K₀ + (|δ|/β) d²/(4t)}`,
by Lemma `Harnack-form` for the time-reversed kernel. -/
lemma comparison_neg {A Λ δ T β t : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : δ < 0) (hβ : 0 < β)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ δ T) (ht : 0 < t) (htT : (1 + β) * t < T)
    (z x y : X) :
    K.p ((1 + β) * t) z x ≤ K.p t z y *
      Real.exp ((Λ * T + 2 * A) * β / (-δ) + (-δ / β) * dist x y ^ 2 / (4 * t)) := by
  set H := K.toHeatKernelSpace
  set b := T - t / 2 with hb
  have hmaps : ∀ q ∈ Ioo (0:ℝ) b ×ˢ (univ : Set X),
      ((T - q.1, q.2) : ℝ × X) ∈ Ioo (0:ℝ) T ×ˢ (univ : Set X) := by
    rintro ⟨τ, w⟩ ⟨⟨h1, h2⟩, -⟩
    exact ⟨⟨by simp only [hb] at h2; linarith, by simp only; linarith⟩, mem_univ _⟩
  have hcm : Continuous (fun q : ℝ × X => ((T - q.1, q.2) : ℝ × X)) := by fun_prop
  have hf : ContinuousOn (fun q : ℝ × X => H.logp z (T - q.1) q.2) (Ioo 0 b ×ˢ univ) :=
    (H.logp_cont z (b := T)).comp hcm.continuousOn hmaps
  have hf' : ContinuousOn (fun q : ℝ × X => -H.logp' z (T - q.1) q.2) (Ioo 0 b ×ˢ univ) :=
    ((H.logp'_cont z (b := T)).comp hcm.continuousOn hmaps).neg
  have hderiv : ∀ τ ∈ Ioo (0:ℝ) b, ∀ w,
      HasDerivAt (fun s => H.logp z (T - s) w) (-H.logp' z (T - τ) w) τ := by
    intro τ hτ w
    have hpos : 0 < T - τ := by have := hτ.2; simp only [hb] at this; linarith
    have h1 := H.logp_hasDerivAt z hpos w
    have h3 : HasDerivAt (fun s : ℝ => T - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub T
    have h2 := h1.comp τ h3
    simpa [Function.comp_def] using h2
  have hLYg : ∀ τ ∈ Ioo (0:ℝ) b, H.Floc univ (H.logp z (T - τ)) ∧
      ∀ᵐ w ∂H.μ, H.Γ (H.logp z (T - τ)) w ≤
        (-δ) * (-H.logp' z (T - τ) w) + (Λ + 2 * A / t) + 0 / τ := by
    intro τ hτ
    have hpos : 0 < T - τ := by have := hτ.2; simp only [hb] at this; linarith
    have hlt : T - τ < T := by linarith [hτ.1]
    have hgt : t / 2 < T - τ := by have := hτ.2; simp only [hb] at this; linarith
    obtain ⟨hF, hae⟩ := hsmall (T - τ) hpos hlt z
    refine ⟨hF, ?_⟩
    filter_upwards [hae] with w hw
    have hAt : A / (T - τ) ≤ 2 * A / t := by
      rw [div_le_div_iff₀ hpos ht]; nlinarith
    have e : (-δ) * (-H.logp' z (T - τ) w) = δ * H.logp' z (T - τ) w := by ring
    rw [e, zero_div, add_zero]
    linarith
  have htT' : t < T := by nlinarith
  have hs1 : T - (1 + β) * t ∈ Ioo (0:ℝ) b := ⟨by linarith, by simp only [hb]; nlinarith⟩
  have hs2 : T - t ∈ Ioo (0:ℝ) b := ⟨by linarith, by simp only [hb]; linarith⟩
  have hH := harnack_of_LY H.toEnergyStructure (A := 0) (Λ := Λ + 2 * A / t) (δ := -δ)
    (by linarith) le_rfl (fun s => H.logp z (T - s)) (fun s w => -H.logp' z (T - s) w)
    hf hf' hderiv hLYg hs1 hs2 (by nlinarith) x y
  have e1 : T - (T - (1 + β) * t) = (1 + β) * t := by ring
  have e2 : T - (T - t) = t := by ring
  simp only [e1, e2] at hH
  have hgap : harnackGap 0 (Λ + 2 * A / t) (-δ) (T - (1 + β) * t) (T - t) (dist x y) ≤
      (Λ * T + 2 * A) * β / (-δ) + (-δ / β) * dist x y ^ 2 / (4 * t) := by
    unfold harnackGap
    have e3 : T - t - (T - (1 + β) * t) = β * t := by ring
    rw [e3, zero_div, zero_mul, zero_add]
    have hnd : 0 < -δ := by linarith
    have h1 : (Λ + 2 * A / t) * (β * t) / (-δ) = (Λ * t + 2 * A) * β / (-δ) := by
      field_simp
    have h2 : (-δ) * dist x y ^ 2 / (4 * (β * t)) = (-δ / β) * dist x y ^ 2 / (4 * t) := by
      field_simp
    rw [h1, h2]
    have hle : (Λ * t + 2 * A) * β ≤ (Λ * T + 2 * A) * β := by
      have := mul_nonneg (mul_nonneg hΛ hβ.le) (sub_nonneg.2 htT'.le); nlinarith
    have := (div_le_div_iff_of_pos_right hnd).mpr hle
    linarith
  have hct : 0 < (1 + β) * t := by positivity
  have ep1 : K.p ((1 + β) * t) z x = Real.exp (H.logp z ((1 + β) * t) x) :=
    (Real.exp_log (K.pos _ hct z x)).symm
  have ep2 : K.p t z y = Real.exp (H.logp z t y) := (Real.exp_log (K.pos t ht z y)).symm
  rw [ep1, ep2, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- (LY-delta-comparison) for `δ = 0`, at equal times:
`p_t(z,x) ≤ p_t(z,y) e^{2(ΛT + A) + (1/2) d²/(4t)}`. -/
lemma comparison_zero {A Λ T t : ℝ} (_hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ 0 T) (ht : 0 < t) (htT : t < T) (z x y : X) :
    K.p (1 * t) z x ≤ K.p t z y *
      Real.exp (2 * (Λ * T + A) + (1 / 2) * dist x y ^ 2 / (4 * t)) := by
  set H := K.toHeatKernelSpace
  have hc : ContinuousOn (fun q : ℝ × X => H.logp z t q.2) (Ioo 0 t ×ˢ univ) := by
    have hcm : Continuous (fun q : ℝ × X => ((t, q.2) : ℝ × X)) := by fun_prop
    exact (H.logp_cont z (b := T)).comp hcm.continuousOn
      (fun q _ => ⟨⟨ht, htT⟩, mem_univ _⟩)
  have hLYg : ∀ τ ∈ Ioo (0:ℝ) t, H.Floc univ ((fun _ : ℝ => H.logp z t) τ) ∧
      ∀ᵐ w ∂H.μ, H.Γ ((fun _ : ℝ => H.logp z t) τ) w ≤
        (1 / 8) * (fun _ _ => (0:ℝ)) τ w + (Λ + A / t) + 0 / τ := by
    intro τ _
    obtain ⟨hF, hae⟩ := hsmall t ht htT z
    refine ⟨hF, ?_⟩
    filter_upwards [hae] with w hw
    simp only [mul_zero, zero_div, add_zero, zero_add] at hw ⊢
    linarith
  have hH := harnack_of_LY H.toEnergyStructure (A := 0) (Λ := Λ + A / t) (δ := 1 / 8)
    (by norm_num) le_rfl (fun _ => H.logp z t) (fun _ _ => 0) hc continuousOn_const
    (fun τ _ w => hasDerivAt_const τ _) hLYg (s := t / 4) (t := t / 2)
    ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith) x y
  have hgap : harnackGap 0 (Λ + A / t) (1 / 8) (t / 4) (t / 2) (dist x y) ≤
      2 * (Λ * T + A) + (1 / 2) * dist x y ^ 2 / (4 * t) := by
    unfold harnackGap
    have e3 : t / 2 - t / 4 = t / 4 := by ring
    rw [e3, zero_div, zero_mul, zero_add]
    have h1 : (Λ + A / t) * (t / 4) / (1 / 8) = 2 * (Λ * t + A) := by field_simp; ring
    have h2 : 1 / 8 * dist x y ^ 2 / (4 * (t / 4)) = (1 / 2) * dist x y ^ 2 / (4 * t) := by
      field_simp; ring
    rw [h1, h2]
    have : Λ * t ≤ Λ * T := mul_le_mul_of_nonneg_left htT.le hΛ
    linarith
  rw [one_mul]
  have ep1 : K.p t z x = Real.exp (H.logp z t x) := (Real.exp_log (K.pos t ht z x)).symm
  have ep2 : K.p t z y = Real.exp (H.logp z t y) := (Real.exp_log (K.pos t ht z y)).symm
  rw [ep1, ep2, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Lemma `LY-delta-lower-bound`** (as stated: `A, Λ ≥ 0`, any real `δ`): if `X` has two
distinct points and the kernel inequality holds for `0 < t < T`, then `δ ≥ 1`. -/
theorem one_le_delta_real {A Λ δ T : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hT : 0 < T)
    (hsmall : K.toHeatKernelSpace.LYBelow A Λ δ T) {x₀ y₀ : X} (hxy : x₀ ≠ y₀) : 1 ≤ δ := by
  rcases lt_trichotomy δ 0 with hδ | hδ | hδ
  · exfalso
    have hβ : 0 < -2 * δ := by linarith
    have hκ : -δ / (-2 * δ) = 1 / 2 := by
      rw [div_eq_iff (by linarith : (-2 * δ) ≠ 0)]; ring
    refine K.false_of_comparison (c := 1 + -2 * δ) (κ := 1 / 2)
      (K0 := (Λ * T + 2 * A) * (-2 * δ) / (-δ)) (T := T / (1 + -2 * δ))
      (by linarith) (by norm_num) (by norm_num) (by positivity) ?_ hxy
    intro t ht htT z x y
    have htT' : (1 + -2 * δ) * t < T := by
      rw [lt_div_iff₀ (by linarith)] at htT; linarith
    have := K.comparison_neg hA hΛ hδ hβ hsmall ht htT' z x y
    rwa [hκ] at this
  · exfalso
    subst hδ
    exact K.false_of_comparison (c := 1) (κ := 1 / 2) (K0 := 2 * (Λ * T + A)) (T := T)
      one_pos (by norm_num) (by norm_num) hT
      (fun t ht htT z x y => K.comparison_zero hA hΛ hsmall ht htT z x y) hxy
  · exact K.one_le_delta hT hδ hsmall hxy

end ShortTimeKernel

end LiYau
