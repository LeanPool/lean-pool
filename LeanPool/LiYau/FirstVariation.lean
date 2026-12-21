/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.KT

/-!
# Lemma `first-variation`(c) for elements of `𝓕` (paper, Section 3.1)

`PoincareKernel` adds the facts on the form domain `𝓕` used in Section 3.4:
* `Fd h` : `h` (a fixed Borel version) belongs to `𝓕`;
* `ibpF` : `∂ₛ P_s h(x) = -∫ Γ(p_s(x,·), h) dμ` for `h ∈ 𝓕` (Lemma `kernel-L2`, (IBP));
* `ae_convF` : `P_{s_j} h → h` a.e. along some `s_j ↓ 0` (strong continuity in `L²`);
* `test_fn` : the product and truncation rules [FOT, §3.2] together with
  Lemma `Lipschitz-calculus`(a), in the form (gradient-test): for `f ∈ 𝓕_loc(U)`, a Lipschitz
  cutoff `0 ≤ χ ≤ 1` with compact support in `U`, and `Δ ≥ 0`, the function
  `h = χ min(Δ, (f - a)₊)` belongs to `𝓕` and `√Γ(h) ≤ 1_{χ ≠ 0} √Γ(f) + Δ Lip(χ)` a.e.

We prove Lemma `first-variation`(c):
`|P_T h(x) - h(x)| ≤ ∫ K_T(x,z) √Γ(h)(z) dμ(z)` for a.e. `x`, as an inequality in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- The form-domain inputs of Section 3.4. -/
structure PoincareKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends GradientKernel X where
  /-- `Fd h` : the function `h` is a version of an element of `𝓕`. -/
  Fd : (X → ℝ) → Prop
  /-- Lemma `kernel-L2` and (IBP): `∂ₛ P_s h(x) = -∫ Γ(p_s(x,·), h) dμ` for `h ∈ 𝓕`. -/
  ibpF : ∀ h, Fd h → ∀ x : X, ∀ s > 0,
    HasDerivAt (fun s => ∫ z, p s x z * h z ∂μ) (-∫ z, Γb (p s x) h z ∂μ) s
  /-- Strong continuity of `P_s` in `L²` at `s = 0`, along a subsequence a.e. -/
  ae_convF : ∀ h, Fd h → ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z, p (s n) x z * h z ∂μ) atTop (𝓝 (h x))
  /-- Product and truncation rules [FOT, §3.2], Lemma `Lipschitz-calculus`(a):
  paper (gradient-test). -/
  test_fn : ∀ (f : X → ℝ) (U : Set X), IsOpen U → Floc U f →
    ∀ (χ : X → ℝ) (k : NNReal), LipschitzWith k χ → (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) →
    HasCompactSupport χ → tsupport χ ⊆ U → ∀ a Δ : ℝ, 0 ≤ Δ →
    Fd (fun z => χ z * min Δ (max (f z - a) 0)) ∧
    ∀ᵐ z ∂μ, Real.sqrt (Γ (fun z => χ z * min Δ (max (f z - a) 0)) z) ≤
      (Function.support χ).indicator (fun z => Real.sqrt (Γ f z)) z + Δ * k

namespace PoincareKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (G : PoincareKernel X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- `|Γ(p_r(x,·), h)| ≤ H_r(x,·) √Γ(h)` a.e. (Cauchy–Schwarz, chain rule, (ana-LY)). -/
lemma Γb_le_Hk_sqrt {A Λ δ : ℝ} (hLY : G.LY A Λ δ) (h : X → ℝ) {r : ℝ} (hr : 0 < r) (x : X) :
    ∀ᵐ z ∂G.μ, |G.Γb (G.p r x) h z| ≤ G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z) := by
  filter_upwards [G.cs (G.p r x) h, G.chain_log r hr x, (hLY r hr x).2] with z h1 h3 h4
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [h3]
  change Real.sqrt (G.p r x z ^ 2 * G.Γ (fun y => Real.log (G.p r x y)) z) ≤
    Real.sqrt (G.p r x z * (G.p r x z * (δ * (G.p' r x z / G.p r x z) + Λ + A / r)))
  apply Real.sqrt_le_sqrt
  have : G.Γ (fun y => Real.log (G.p r x y)) z ≤ δ * (G.p' r x z / G.p r x z) + Λ + A / r := h4
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (G.p r x z))]

/-- Joint measurability of `(r, z) ↦ H_r(x,z)` on `(0,T] × X`. -/
lemma Hk_aemeas (A Λ δ T : ℝ) (x : X) :
    AEMeasurable (fun q : ℝ × X => G.Hk A Λ δ q.1 x q.2)
      ((volume.restrict (Ioc 0 T)).prod G.μ) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hc : ContinuousOn (fun q : ℝ × X => G.Hk A Λ δ q.1 x q.2) (Ioc 0 T ×ˢ univ) :=
    (G.Hk_contOn A Λ δ x).mono (Set.prod_mono Ioc_subset_Ioi_self subset_rfl)
  have h2 := hc.aemeasurable (μ := (volume : Measure ℝ).prod G.μ)
    (measurableSet_Ioc.prod MeasurableSet.univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

/-- The bound of Lemma `first-variation`, at a fixed point `x` and for `0 < s ≤ T`:
`|P_T h(x) - P_s h(x)| ≤ ∫ K_T(x,z) √Γ(h)(z) dμ(z)`. -/
theorem fv_bound {A Λ δ : ℝ} (_hA : 0 < A) (_hΛ : 0 ≤ Λ) (_hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {h : X → ℝ} (hh : G.Fd h) {T : ℝ} (_hT : 0 < T) (x : X) {s : ℝ} (hs : 0 < s)
    (hsT : s ≤ T) :
    ENNReal.ofReal |∫ z, G.p T x z * h z ∂G.μ - ∫ z, G.p s x z * h z ∂G.μ| ≤
      ∫⁻ z, G.KT A Λ δ T x z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hgm : Measurable fun z => Real.sqrt (G.Γ h z) := (G.Γ_measurable h).sqrt
  -- the joint integrand
  have hFm : AEMeasurable (fun q : ℝ × X => ENNReal.ofReal (G.Hk A Λ δ q.1 x q.2) *
      ENNReal.ofReal (Real.sqrt (G.Γ h q.2))) ((volume.restrict (Ioc 0 T)).prod G.μ) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (G.Hk_aemeas A Λ δ T x)).mul
      ((ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd)).aemeasurable)
  -- Tonelli
  have hTon : ∫⁻ z, G.KT A Λ δ T x z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ =
      ∫⁻ r in Ioc 0 T, ∫⁻ z, ENNReal.ofReal (G.Hk A Λ δ r x z) *
        ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ := by
    rw [lintegral_lintegral_swap hFm]
    refine lintegral_congr fun z => ?_
    unfold GradientKernel.KT
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [hTon]
  set b : ℝ → ENNReal := fun r => ∫⁻ z, ENNReal.ofReal (G.Hk A Λ δ r x z) *
    ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ with hb
  by_cases hJ : ∫⁻ r in Ioc 0 T, b r = ⊤
  · rw [hJ]; exact le_top
  have hbm : AEMeasurable b (volume.restrict (Ioc 0 T)) := hFm.lintegral_prod_right'
  have hbfin : ∀ᵐ r ∂volume, r ∈ Ioc 0 T → b r < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).mp (ae_lt_top' hbm hJ)
  -- the derivative bound
  set F : ℝ → ℝ := fun r => ∫ z, G.p r x z * h z ∂G.μ with hF
  set F' : ℝ → ℝ := fun r => -∫ z, G.Γb (G.p r x) h z ∂G.μ with hF'
  have hFd : ∀ r > 0, HasDerivAt F (F' r) r := fun r hr => G.ibpF h hh x r hr
  have hF'le : ∀ r > 0, b r < ⊤ → |F' r| ≤ (b r).toReal := by
    intro r hr hbr
    have hcont : Continuous fun z => G.Hk A Λ δ r x z :=
      (G.Hk_contOn A Λ δ x).comp_continuous
        (by fun_prop : Continuous fun z : X => ((r, z) : ℝ × X)) (fun z => ⟨hr, mem_univ _⟩)
    have hnn : ∀ z, 0 ≤ G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z) := fun z =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have heq : (fun z => ENNReal.ofReal (G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z))) =
        fun z => ENNReal.ofReal (G.Hk A Λ δ r x z) * ENNReal.ofReal (Real.sqrt (G.Γ h z)) :=
      funext fun z => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    have hmeas : AEStronglyMeasurable (fun z => G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z)) G.μ :=
      (hcont.measurable.mul hgm).aestronglyMeasurable
    have hI : Integrable (fun z => G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z)) G.μ := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), heq]
      exact hbr
    have hval : ∫ z, G.Hk A Λ δ r x z * Real.sqrt (G.Γ h z) ∂G.μ = (b r).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas, heq]
    rw [← hval, hF', abs_neg]
    have := norm_integral_le_of_norm_le (f := fun z => G.Γb (G.p r x) h z) hI
      ((G.Γb_le_Hk_sqrt hLY h hr x).mono fun z hz => by rwa [Real.norm_eq_abs])
    rwa [Real.norm_eq_abs] at this
  -- integrability of the derivative on `(s, T]`
  have hbI : IntegrableOn (fun r => (b r).toReal) (Ioc 0 T) :=
    integrable_toReal_of_lintegral_ne_top hbm hJ
  have hF'm : AEStronglyMeasurable F' (volume.restrict (Ioc s T)) := by
    refine (measurable_deriv F).aestronglyMeasurable.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    exact (hFd r (hs.trans hr.1)).deriv
  have hF'I : IntegrableOn F' (Ioc s T) := by
    refine (hbI.mono_set (Ioc_subset_Ioc_left hs.le)).mono' hF'm ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hbfin] with r hr hrs
    rw [Real.norm_eq_abs]
    exact hF'le r (hs.trans hrs.1) (hr ⟨hs.trans hrs.1, hrs.2⟩)
  have hFTC : ∫ r in s..T, F' r = F T - F s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hFd r (by rw [uIcc_of_le hsT] at hr; exact hs.trans_le hr.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr hF'I)
  have hbound : |F T - F s| ≤ ∫ r in s..T, (b r).toReal := by
    rw [← hFTC, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hsT ?_
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
        (hbI.mono_set (Ioc_subset_Ioc_left hs.le)))
    filter_upwards [hbfin] with r hr hrs
    rw [Real.norm_eq_abs]
    exact hF'le r (hs.trans hrs.1) (hr ⟨hs.trans hrs.1, hrs.2⟩)
  have hval : ∫ r in s..T, (b r).toReal = (∫⁻ r in Ioc s T, b r).toReal := by
    rw [intervalIntegral.integral_of_le hsT]
    refine integral_toReal (hbm.mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_left hs.le) le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hbfin] with r hr hrs
    exact hr ⟨hs.trans hrs.1, hrs.2⟩
  have hmono : (∫⁻ r in Ioc s T, b r).toReal ≤ (∫⁻ r in Ioc 0 T, b r).toReal :=
    ENNReal.toReal_mono hJ (lintegral_mono_set (Ioc_subset_Ioc_left hs.le))
  calc ENNReal.ofReal |F T - F s| ≤ ENNReal.ofReal (∫⁻ r in Ioc 0 T, b r).toReal :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ r in Ioc 0 T, b r := ENNReal.ofReal_toReal hJ

/-- Paper, Lemma `first-variation`(c): for `h ∈ 𝓕` and `T > 0`, for almost every `x`,
`|P_T h(x) - h(x)| ≤ ∫ K_T(x,z) √Γ(h)(z) dμ(z)`. -/
theorem first_variation_F {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {h : X → ℝ} (hh : G.Fd h) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal |∫ z, G.p T x z * h z ∂G.μ - h x| ≤
      ∫⁻ z, G.KT A Λ δ T x z * ENNReal.ofReal (Real.sqrt (G.Γ h z)) ∂G.μ := by
  obtain ⟨s, hs0, hslim, hconv⟩ := G.ae_convF h hh
  filter_upwards [hconv] with x hx
  have hev : ∀ᶠ n in atTop, s n < T := hslim.eventually (Iio_mem_nhds hT)
  have hlim : Tendsto (fun n => ENNReal.ofReal |∫ z, G.p T x z * h z ∂G.μ -
      ∫ z, G.p (s n) x z * h z ∂G.μ|) atTop
      (𝓝 (ENNReal.ofReal |∫ z, G.p T x z * h z ∂G.μ - h x|)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hx))
  exact le_of_tendsto hlim (hev.mono fun n hn =>
    G.fv_bound hA hΛ hδ hLY hh hT x (hs0 n) hn.le)

end PoincareKernel

end LiYau
