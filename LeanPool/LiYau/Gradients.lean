/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Doubling

/-!
# Integrated gradient estimates (paper, Section 3.1, Lemma `ana-gradients`)

`GradientKernel` adds the remaining classical inputs used in Sections 3.1–3.2.
Under `LY(A, Λ, δ)` we prove, with `q_t = δ ∂ₜ log p_t + Λ + A/t ≥ 0`,
* `∫ p_t(x,y) q_t(x,y) dμ(y) ≤ Λ + A/t`   (this is `∫ H_t²/p_t`, paper (3.1)),
* `∫ H_t(x,y) dμ(y) ≤ √(Λ + A/t)` where `H_t = √(p_t · p_t q_t)`  (paper (3.2)).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau



/-- Further classical inputs (FOT, Sturm). -/
structure GradientKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends HeatKernelSpace X where
  /-- The bilinear energy density `Γ(f, g)`. -/
  Γb : (X → ℝ) → (X → ℝ) → X → ℝ
  /-- We use Borel versions of the energy densities. -/
  Γ_measurable : ∀ f, Measurable (Γ f)
  /-- Sub-Markov property: `m_x(t) = ∫ p_t(x,y) dμ(y) ≤ 1` (paper (2.mass)). -/
  mass_le_one : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ ≤ 1
  /-- `m_x` is nonincreasing (`P_{t}1 = P_s P_{t-s} 1 ≤ P_s 1`). -/
  mass_antitone : ∀ x, ∀ s t : ℝ, 0 < s → s ≤ t → ∫ y, p t x y ∂μ ≤ ∫ y, p s x y ∂μ
  /-- Chain rule: `Γ(p_t(x,·)) = p_t(x,·)² Γ(log p_t(x,·))`. -/
  chain_log : ∀ t > 0, ∀ x, ∀ᵐ y ∂μ,
    Γ (p t x) y = p t x y ^ 2 * Γ (fun y => Real.log (p t x y)) y
  /-- Cauchy–Schwarz for energy densities. -/
  cs : ∀ f g, ∀ᵐ z ∂μ, |Γb f g z| ≤ Real.sqrt (Γ f z) * Real.sqrt (Γ g z)
  /-- Integration by parts (paper (2.IBP) and Lemma `kernel-L2`):
  `∂ₛ P_s h(x) = ⟨L p_s(x,·), h⟩ = -∫ Γ(p_s(x,·), h) dμ` for Lipschitz `h` with compact support. -/
  ibp : ∀ h : X → ℝ, (∃ k, LipschitzWith k h) → HasCompactSupport h → ∀ x, ∀ s > 0,
    HasDerivAt (fun s => ∫ z, p s x z * h z ∂μ) (-∫ z, Γb (p s x) h z ∂μ) s
  /-- Continuity of `x ↦ P_s h(x)` (paper, Lemma `kernel-L2`(a)). -/
  Ph_continuous : ∀ h : X → ℝ, (∃ k, LipschitzWith k h) → HasCompactSupport h → ∀ s > 0,
    Continuous fun x => ∫ z, p s x z * h z ∂μ
  /-- Strong continuity of the semigroup in `L²(X, μ)` at `s = 0` [FOT]. -/
  l2_strong : ∀ h : X → ℝ, (∃ k, LipschitzWith k h) → HasCompactSupport h →
    (∀ s > 0, Integrable (fun x => (∫ z, p s x z * h z ∂μ - h x) ^ 2) μ) ∧
    Tendsto (fun s => ∫ x, (∫ z, p s x z * h z ∂μ - h x) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : GradientKernel X)

omit [OpensMeasurableSpace X] in
lemma p_cont {t : ℝ} (ht : 0 < t) (x : X) : Continuous (G.p t x) :=
  G.cont.comp_continuous (by fun_prop : Continuous fun y : X => ((t, x, y) : ℝ × X × X))
    (fun _ => ⟨ht, mem_univ _⟩)

omit [OpensMeasurableSpace X] in
lemma p'_cont {t : ℝ} (ht : 0 < t) (x : X) : Continuous (G.p' t x) :=
  G.cont'.comp_continuous (by fun_prop : Continuous fun y : X => ((t, x, y) : ℝ × X × X))
    (fun _ => ⟨ht, mem_univ _⟩)

/-- `q_t(x,y) = δ ∂ₜ log p_t(x,y) + Λ + A/t`. -/
noncomputable def q (A Λ δ t : ℝ) (x y : X) : ℝ := δ * G.logp' x t y + Λ + A / t

omit [OpensMeasurableSpace X] in
lemma q_cont {A Λ δ t : ℝ} (ht : 0 < t) (x : X) : Continuous (G.q A Λ δ t x) := by
  unfold q HeatKernelSpace.logp'
  have := (G.p'_cont ht x).div (G.p_cont ht x) (fun y => ne_of_gt (G.pos t ht x y))
  exact ((continuous_const.mul this).add continuous_const).add continuous_const

omit [OpensMeasurableSpace X] in
/-- Paper (2.q-nonnegative): under `LY`, `q_t ≥ 0` everywhere. -/
lemma q_nonneg {A Λ δ : ℝ} (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) (x y : X) :
    0 ≤ G.q A Λ δ t x y := by
  have := G.isOpenPosMeasure
  refine nonneg_of_ae_nonneg G.μ (G.q_cont ht x) ?_ y
  filter_upwards [(hLY t ht x).2] with z hz
  exact le_trans (G.Γ_nonneg _ _) hz

omit [OpensMeasurableSpace X] in
/-- `p q = δ ∂ₜ p + (Λ + A/t) p`. -/
lemma p_mul_q (A Λ δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : X) :
    G.p t x y * G.q A Λ δ t x y = δ * G.p' t x y + (Λ + A / t) * G.p t x y := by
  have := ne_of_gt (G.pos t ht x y)
  unfold q HeatKernelSpace.logp'; field_simp; ring

/-- Paper, Lemma `ana-gradients`, (3.1): `∫ p_t q_t dμ ≤ Λ + A/t`. -/
theorem fisher {A Λ δ : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => G.p t x y * G.q A Λ δ t x y) G.μ ∧
      ∫ y, G.p t x y * G.q A Λ δ t x y ∂G.μ ≤ Λ + A / t := by
  -- the weight w(r) = exp(Λ r/δ + (A/δ) log r)
  set w : ℝ → ℝ := fun r => Real.exp (Λ / δ * r + A / δ * Real.log r) with hw
  set w' : ℝ → ℝ := fun r => w r * (Λ / δ + A / δ * r⁻¹) with hw'
  have hwd : ∀ r > 0, HasDerivAt w (w' r) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => Λ / δ * r + A / δ * Real.log r) (Λ / δ + A / δ * r⁻¹) r := by
      exact (((hasDerivAt_id' r).const_mul (Λ / δ)).add
        ((Real.hasDerivAt_log (ne_of_gt hr)).const_mul (A / δ))).congr_deriv (by ring)
    exact h1.exp
  have hwpos : ∀ r, 0 < w r := fun r => Real.exp_pos _
  have hw'nn : ∀ r > 0, 0 ≤ w' r := fun r hr =>
    mul_nonneg (hwpos r).le (by positivity)
  -- Φ_y(r) = w(r) p_r(x,y), with derivative (w/δ) p q ≥ 0
  set D : ℝ → X → ℝ := fun r y => w r / δ * (G.p r x y * G.q A Λ δ r x y) with hD
  have hΦd : ∀ y, ∀ r > 0, HasDerivAt (fun r => w r * G.p r x y) (D r y) r := by
    intro y r hr
    have := (hwd r hr).mul (G.hasDerivAt r hr x y)
    convert this using 1
    simp only [hD, hw']
    rw [G.p_mul_q A Λ δ hr x y]
    field_simp; ring
  have hDnn : ∀ r > 0, ∀ y, 0 ≤ D r y := fun r hr y =>
    mul_nonneg (div_nonneg (hwpos r).le hδ.le)
      (mul_nonneg (G.pos r hr x y).le (G.q_nonneg hLY hr x y))
  have hΦmono : ∀ y, MonotoneOn (fun r => w r * G.p r x y) (Ioi 0) := by
    intro y
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) ?_ ?_ ?_
      (f' := fun r => D r y)
    · exact fun r hr => (hΦd y r hr).continuousAt.continuousWithinAt
    · intro r hr; rw [interior_Ioi] at hr; exact (hΦd y r hr).hasDerivWithinAt
    · intro r hr; rw [interior_Ioi] at hr; exact hDnn r hr y
  -- difference quotients along ε_n = 1/(n+1)
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hεlim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hεpos)
  set g : ℕ → X → ℝ := fun n y => (w (t + ε n) * G.p (t + ε n) x y - w t * G.p t x y) / ε n
    with hg
  have hgnn : ∀ n y, 0 ≤ g n y := by
    intro n y
    refine div_nonneg (sub_nonneg.mpr ?_) (hεpos n).le
    exact hΦmono y ht (show (0:ℝ) < t + ε n by linarith [hεpos n]) (by linarith [hεpos n])
  have hglim : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (D t y)) := by
    intro y
    have h := (hΦd y t ht).tendsto_slope_zero_right
    have := h.comp hεlim
    refine this.congr fun n => ?_
    simp only [Function.comp, hg, smul_eq_mul]
    field_simp
  have hgint : ∀ n, Integrable (g n) G.μ := by
    intro n
    have ht' : 0 < t + ε n := by linarith [hεpos n]
    exact (((G.integrable _ ht' x).const_mul _).sub ((G.integrable t ht x).const_mul _)).div_const _
  have hgI : ∀ n, ∫ y, g n y ∂G.μ ≤ (w (t + ε n) - w t) / ε n := by
    intro n
    have ht' : 0 < t + ε n := by linarith [hεpos n]
    have e : ∫ y, g n y ∂G.μ = (w (t + ε n) * ∫ y, G.p (t + ε n) x y ∂G.μ
        - w t * ∫ y, G.p t x y ∂G.μ) / ε n := by
      simp only [hg]
      rw [integral_div, integral_sub ((G.integrable _ ht' x).const_mul _)
        ((G.integrable t ht x).const_mul _), integral_const_mul, integral_const_mul]
    rw [e]
    apply div_le_div_of_nonneg_right _ (hεpos n).le
    have hm1 := G.mass_le_one t ht x
    have hm2 := G.mass_antitone x t (t + ε n) ht (by linarith [hεpos n])
    have hm0 : 0 ≤ ∫ y, G.p t x y ∂G.μ := integral_nonneg fun y => (G.pos t ht x y).le
    have hwmono : w t ≤ w (t + ε n) := by
      simp only [hw]
      apply Real.exp_le_exp.mpr
      have := Real.log_le_log ht (by linarith [hεpos n] : t ≤ t + ε n)
      have := mul_le_mul_of_nonneg_left this (div_nonneg hA hδ.le)
      have := mul_le_mul_of_nonneg_left (by linarith [hεpos n] : t ≤ t + ε n) (div_nonneg hΛ hδ.le)
      linarith
    nlinarith [hwpos (t + ε n), hwpos t]
  have hwlim : Tendsto (fun n => (w (t + ε n) - w t) / ε n) atTop (𝓝 (w' t)) := by
    have := ((hwd t ht).tendsto_slope_zero_right).comp hεlim
    refine this.congr fun n => ?_
    simp only [Function.comp, smul_eq_mul]
    field_simp
  -- Fatou
  have hDmeas : Measurable (D t) := by
    have := (G.p_cont ht x).mul (G.q_cont (A := A) (Λ := Λ) (δ := δ) ht x)
    exact (continuous_const.mul this).measurable
  have hgmeas : ∀ n, Measurable fun y => ENNReal.ofReal (g n y) := by
    intro n
    have ht' : 0 < t + ε n := by linarith [hεpos n]
    exact ENNReal.measurable_ofReal.comp
      ((((continuous_const.mul (G.p_cont ht' x)).sub
        (continuous_const.mul (G.p_cont ht x))).div_const _).measurable)
  have hfatou : ∫⁻ y, ENNReal.ofReal (D t y) ∂G.μ ≤ ENNReal.ofReal (w' t) := by
    calc ∫⁻ y, ENNReal.ofReal (D t y) ∂G.μ
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂G.μ := by
          congr 1; ext y
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hglim y)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂G.μ) atTop :=
          lintegral_liminf_le hgmeas
      _ = liminf (fun n => ENNReal.ofReal (∫ y, g n y ∂G.μ)) atTop := by
          congr 1; ext n
          exact (ofReal_integral_eq_lintegral_ofReal (hgint n)
            (Eventually.of_forall (hgnn n))).symm
      _ ≤ liminf (fun n => ENNReal.ofReal ((w (t + ε n) - w t) / ε n)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hgI n))
      _ = ENNReal.ofReal (w' t) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp hwlim).liminf_eq
  have hfin : ∫⁻ y, ENNReal.ofReal (D t y) ∂G.μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou
  have hDint : Integrable (D t) G.μ := by
    have := integrable_toReal_of_lintegral_ne_top
      (ENNReal.measurable_ofReal.comp hDmeas).aemeasurable hfin
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hDnn t ht y)]
  have hDle : ∫ y, D t y ∂G.μ ≤ w' t := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hDnn t ht))
      hDmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (hw'nn t ht) hfatou
  -- conclusion
  have hfun : (fun y => G.p t x y * G.q A Λ δ t x y) = fun y => δ / w t * D t y := by
    have hw0 := ne_of_gt (hwpos t)
    ext y; simp only [hD]; field_simp
  rw [hfun]
  refine ⟨hDint.const_mul _, ?_⟩
  rw [integral_const_mul]
  calc δ / w t * ∫ y, D t y ∂G.μ ≤ δ / w t * w' t :=
        mul_le_mul_of_nonneg_left hDle (div_nonneg hδ.le (hwpos t).le)
    _ = Λ + A / t := by
        have hw0 := ne_of_gt (hwpos t)
        simp only [hw']; field_simp

/-- `H_t(x,y) = √(p_t(x,y) · p_t(x,y) q_t(x,y))`. -/
noncomputable def Hk (A Λ δ t : ℝ) (x y : X) : ℝ :=
  Real.sqrt (G.p t x y * (G.p t x y * G.q A Λ δ t x y))

/-- Paper, Lemma `ana-gradients`, (3.2): `∫ H_t(x,y) dμ(y) ≤ √(Λ + A/t)`. -/
theorem Hk_integral {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (G.Hk A Λ δ t x) G.μ ∧ ∫ y, G.Hk A Λ δ t x y ∂G.μ ≤ Real.sqrt (Λ + A / t) := by
  obtain ⟨hI, hIle⟩ := G.fisher hA.le hΛ hδ hLY ht x
  set c := Λ + A / t with hc
  have hc0 : 0 < c := by positivity
  set l := Real.sqrt c with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr hc0
  have hll : l * l = c := Real.mul_self_sqrt hc0.le
  have hpw : ∀ y, G.Hk A Λ δ t x y ≤ (l * G.p t x y + (G.p t x y * G.q A Λ δ t x y) / l) / 2 := by
    intro y
    have ha := (G.pos t ht x y).le
    have hb := mul_nonneg ha (G.q_nonneg hLY ht x y)
    set a := G.p t x y; set b := a * G.q A Λ δ t x y
    have hs : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    unfold Hk; rw [hs]
    have hsa := Real.mul_self_sqrt ha; have hsb := Real.mul_self_sqrt hb
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), add_div' _ _ _ (ne_of_gt hl0)]
    rw [le_div_iff₀ hl0] at *
    · nlinarith [sq_nonneg (l * Real.sqrt a - Real.sqrt b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hbound : Integrable (fun y => (l * G.p t x y + (G.p t x y * G.q A Λ δ t x y) / l) / 2) G.μ :=
    (((G.integrable t ht x).const_mul l).add (hI.div_const l)).div_const 2
  have hmeas : Continuous (G.Hk A Λ δ t x) := by
    unfold Hk
    have := (G.p_cont ht x).mul ((G.p_cont ht x).mul (G.q_cont (A := A) (Λ := Λ) (δ := δ) ht x))
    exact this.sqrt
  have hHint : Integrable (G.Hk A Λ δ t x) G.μ :=
    hbound.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold Hk; exact Real.sqrt_nonneg _)]
      exact hpw y)
  refine ⟨hHint, ?_⟩
  calc ∫ y, G.Hk A Λ δ t x y ∂G.μ
      ≤ ∫ y, (l * G.p t x y + (G.p t x y * G.q A Λ δ t x y) / l) / 2 ∂G.μ :=
        integral_mono hHint hbound hpw
    _ = (l * ∫ y, G.p t x y ∂G.μ + (∫ y, G.p t x y * G.q A Λ δ t x y ∂G.μ) / l) / 2 := by
        rw [integral_div, integral_add ((G.integrable t ht x).const_mul l) (hI.div_const l),
          integral_const_mul, integral_div]
    _ ≤ (l * 1 + c / l) / 2 := by
        have := G.mass_le_one t ht x
        gcongr
    _ = l := by field_simp; nlinarith [hll]

end GradientKernel

end LiYau
