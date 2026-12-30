/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapted from DiffChart3, DiffChart4 and WeightedIBPEuclid in the upstream project.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartGradientLimit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # The weak gradient in preferred charts -/

@[expose] public section

open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff ENNReal Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

section Pairing

theorem tendsto_integral_inner_of_tendsto {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Measure α} (θ : α → E)
    (hθ : MemLp θ 2 ν) (G : ℕ → Lp E 2 ν) (G₀ : Lp E 2 ν) (h : Tendsto G atTop (𝓝 G₀)) :
    Tendsto (fun n ↦ ∫ z, inner ℝ (θ z) (G n z) ∂ν) atTop
      (𝓝 (∫ z, inner ℝ (θ z) (G₀ z) ∂ν)) := by
  have key : ∀ K : Lp E 2 ν, inner ℝ (hθ.toLp θ) K = ∫ z, inner ℝ (θ z) (K z) ∂ν := by
    intro K
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hθ] with z hz
    rw [hz]
  have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hθ.toLp θ)) h
  simpa only [key] using this

end Pairing

section Test

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

omit [MeasurableSpace M] [BorelSpace M] in
theorem ae_chartNu_mem_target : ∀ᵐ z ∂(chartNu F V x₀), z ∈ (chartAt F x₀).target :=
  (chartNu_ac F x₀).ae_le (ae_restrict_mem (chartAt F x₀).open_target.measurableSet)

include hV hμ in
/-- A function continuous on the chart target and supported (inside the target) in a compact
subset of it is in `L²(ν)`. -/
theorem memLp_chartNu_of_continuousOn {W : Type*} [NormedAddCommGroup W] {θ : F → W} {K : Set F}
    (hK : IsCompact K) (hKT : K ⊆ (chartAt F x₀).target) (hc : ContinuousOn θ (chartAt F x₀).target)
    (hz : ∀ z ∈ (chartAt F x₀).target, z ∉ K → θ z = 0) : MemLp θ 2 (chartNu F V x₀) := by
  let finiteMeasure := isFiniteMeasure_chartNu F hV.continuous hμ x₀
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKT)
  have hasm : AEStronglyMeasurable θ (chartNu F V x₀) :=
    (hc.aestronglyMeasurable (chartAt F x₀).open_target.measurableSet).mono_ac (chartNu_ac F x₀)
  refine MemLp.of_bound hasm (max C 0) ?_
  filter_upwards [ae_chartNu_mem_target F x₀] with z hzT
  by_cases hzK : z ∈ K
  · exact (hC z hzK).trans (le_max_left _ _)
  · rw [hz z hzT hzK]; simp

end Test

section IntegralFDeriv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private theorem integral_fderiv_apply_eq_zero {h : F → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (w : F) : ∫ z, fderiv ℝ h z w = 0 := by
  have hcont : Continuous h := hh.continuous
  have hd : Continuous (fun z ↦ fderiv ℝ h z w) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport (fun z ↦ fderiv ℝ h z w) := by
    have := hc.fderiv (𝕜 := ℝ)
    exact this.comp_left (g := fun L : F →L[ℝ] ℝ ↦ L w) (by simp)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := h)
    (g := fun _ : F ↦ (1 : ℝ)) (v := w)
    (by simpa using hd.integrable_of_hasCompactSupport hdc) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport hc)
    (fun _ _ ↦ hh.differentiable one_ne_zero _) (fun _ _ ↦ differentiableAt_const _)
  simpa using this
end IntegralFDeriv

section IBP

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  (x₀ : M)

/-- Integration by parts in the chart: for a smooth `a` on `M` and `ψ ∈ C_c^∞(F)` supported in the
chart target, `∫ ã ∂_wψ = - ∫ ⟪∇ã, w⟫ ψ`. -/
theorem integral_ibp_chart {a : M → ℝ} (ha : MSmooth F a) {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψT : tsupport ψ ⊆ (chartAt F x₀).target) (w : F) :
    ∫ z, (a ∘ (chartAt F x₀).symm) z * fderiv ℝ ψ z w =
      -∫ z, inner ℝ (chartGrad F x₀ a z) w * ψ z := by
  set φ := chartAt F x₀ with hφ
  set at' : F → ℝ := a ∘ φ.symm with hat
  have hCD := contDiffOn_chartCoord F x₀ ha
  set h : F → ℝ := fun z ↦ at' z * ψ z with hh
  -- ψ and its derivative vanish off the target
  have hψz : ∀ z, z ∉ φ.target → ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := fun z hz ↦
    notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hz (hψT h))
  have hhCD : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ φ.target
    · have h1 : ContDiffAt ℝ 1 at' z :=
        ((hCD.contDiffAt (φ.open_target.mem_nhds hz)).of_le (by simp))
      exact h1.mul (hψ.contDiffAt.of_le (by simp))
    · have : h =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hψz z hz] with y hy
        simp [hh, hy]
      exact (contDiffAt_const).congr_of_eventuallyEq this
  have hhc : HasCompactSupport h := hψc.mul_left
  have hI := integral_fderiv_apply_eq_zero hhCD hhc w
  have hpt : ∀ z, fderiv ℝ h z w =
      inner ℝ (chartGrad F x₀ a z) w * ψ z + at' z * fderiv ℝ ψ z w := by
    intro z
    by_cases hz : z ∈ φ.target
    · have h1 := differentiableAt_chartCoord F x₀ ha hz
      have h2 : DifferentiableAt ℝ ψ z := hψ.differentiable (by simp) z
      have : fderiv ℝ h z = at' z • fderiv ℝ ψ z + ψ z • fderiv ℝ at' z := by
        simp only [hh]
        exact fderiv_mul h1 h2
      rw [this]
      simp only [add_apply, smul_apply, smul_eq_mul,
        chartGrad, gradient, InnerProductSpace.toDual_symm_apply]
      ring
    · have hev := hψz z hz
      have h0 : h =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev] with y hy
        simp [hh, hy]
      rw [h0.fderiv_eq, hev.fderiv_eq, hev.self_of_nhds]
      simp
  simp only [hpt] at hI
  have hKc : IsCompact (tsupport ψ) := hψc
  have hψcont : Continuous ψ := hψ.continuous
  have hdψ : Continuous (fun z ↦ fderiv ℝ ψ z w) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint1 : Integrable (fun z ↦ inner ℝ (chartGrad F x₀ a z) w * ψ z) volume := by
    have hc : ContinuousOn (fun z ↦ inner ℝ (chartGrad F x₀ a z) w * ψ z) (tsupport ψ) :=
      (((continuousOn_chartGrad F x₀ ha).inner continuousOn_const).mul hψcont.continuousOn).mono hψT
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).1
      (hc.integrableOn_compact hKc)
    intro z hz
    by_contra hnz
    apply hz
    have := image_eq_zero_of_notMem_tsupport hnz
    simp [this]
  have hint2 : Integrable (fun z ↦ at' z * fderiv ℝ ψ z w) volume := by
    have hc : ContinuousOn (fun z ↦ at' z * fderiv ℝ ψ z w) (tsupport ψ) :=
      (hCD.continuousOn.mono hψT).mul hdψ.continuousOn
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).1
      (hc.integrableOn_compact hKc)
    intro z hz
    by_contra hnz
    apply hz
    have hev := notMem_tsupport_iff_eventuallyEq.1 hnz
    have : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; simp
    simp [this]
  rw [integral_add hint1 hint2] at hI
  linarith

end IBP

section Coe

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

theorem coeFn_testPullLp (a : testSub F M) :
    (testPullLp F hV hμ x₀ a : F → ℝ) =ᵐ[chartNu F V x₀]
      fun z ↦ (a : M → ℝ) ((chartAt F x₀).symm z) :=
  MemLp.coeFn_toLp
    (memLp_chartPull F hV hμ x₀ a.property.1.continuous.measurable (testSub_memLp F a μ))

omit [IsFiniteMeasure μ] in
theorem coeFn_lpPullLp (u : M →₂[μ] ℝ) :
    (lpPullLp F hV hμ x₀ u : F → ℝ) =ᵐ[chartNu F V x₀]
      fun z ↦ (u : M → ℝ) ((chartAt F x₀).symm z) :=
  MemLp.coeFn_toLp (memLp_chartPull F hV hμ x₀ (Lp.stronglyMeasurable u).measurable (Lp.memLp u))

theorem coeFn_gradLp (a : testSub F M) :
    (gradLp F hV hμ x₀ a : F → F) =ᵐ[chartNu F V x₀] chartGrad F x₀ (a : M → ℝ) :=
  MemLp.coeFn_toLp (memLp_chartGrad F hV hμ x₀ a)

end Coe

section WeakGrad

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

omit [MeasurableSpace M] [BorelSpace M] in
/-- `ν`-integrals are `κ dz`-integrals over the target. -/
theorem integral_chartNu_eq (f : F → ℝ)
    (hV' : AEMeasurable (fun z ↦ ENNReal.ofReal (chartKappa F V x₀ z))
      (volume.restrict (chartAt F x₀).target)) :
    ∫ z, f z ∂(chartNu F V x₀) = ∫ z in (chartAt F x₀).target, chartKappa F V x₀ z * f z := by
  unfold chartNu
  rw [integral_withDensity_eq_integral_toReal_smul₀ hV'
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (chartAt F x₀).open_target.measurableSet fun z hz ↦ ?_
  simp [ENNReal.toReal_ofReal (chartKappa_pos F V x₀ hz).le]

/-- The test fields used to pass the weak gradient identity to the limit are in `L²(ν)`. -/
theorem memLp_chartNu_test_scalar (hV : MSmooth F V) (hμ : IsWeightedVolume F μ V) (x₀ : M)
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (chartAt F x₀).target) (w : F) :
    MemLp (fun z ↦ fderiv ℝ ψ z w / chartKappa F V x₀ z) 2 (chartNu F V x₀) := by
  refine memLp_chartNu_of_continuousOn F hV hμ x₀ hψc hψT ?_ ?_
  · intro z hz
    have hd : Continuous (fun z ↦ fderiv ℝ ψ z w) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hd.continuousWithinAt.div ((continuousOn_chartKappa F hV.continuous x₀) z hz)
      (chartKappa_pos F V x₀ hz).ne'
  · intro z hz hzK
    have hev := notMem_tsupport_iff_eventuallyEq.1 hzK
    have : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; simp
    simp [this]

theorem memLp_chartNu_test_vector (hV : MSmooth F V) (hμ : IsWeightedVolume F μ V) (x₀ : M)
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (chartAt F x₀).target) (w : F) :
    MemLp (fun z ↦ (ψ z / chartKappa F V x₀ z) • w) 2 (chartNu F V x₀) := by
  refine memLp_chartNu_of_continuousOn F hV hμ x₀ hψc hψT ?_ ?_
  · intro z hz
    exact (hψ.continuous.continuousWithinAt.div ((continuousOn_chartKappa F hV.continuous x₀) z hz)
      (chartKappa_pos F V x₀ hz).ne').smul continuousWithinAt_const
  · intro z hz hzK
    have : ψ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    simp [this]

end WeakGrad

section WeakGradLimit

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (x₀ : M)

/-- **Weak gradient identity** for the limit objects: for `ψ ∈ C_c^∞` supported in the chart
target, `∫ u ∂_wψ = - ∫ ⟪G₀, w⟫ ψ`. -/
theorem weak_gradient_identity_of_limit {u : M →₂[μ] ℝ} (a : ℕ → testSub F M)
    (G₀ : Lp F 2 (chartNu F V x₀))
    (hG : Tendsto (fun n ↦ gradLp F hV hμ x₀ (a n)) atTop (𝓝 G₀))
    (hs : Tendsto (fun n ↦ testPullLp F hV hμ x₀ (a n)) atTop (𝓝 (lpPullLp F hV hμ x₀ u)))
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ (chartAt F x₀).target) (w : F) :
    ∫ z, (u : M → ℝ) ((chartAt F x₀).symm z) * fderiv ℝ ψ z w =
      -∫ z, inner ℝ (G₀ z) w * ψ z := by
  set φ := chartAt F x₀ with hφ
  have hTm : MeasurableSet φ.target := φ.open_target.measurableSet
  have hκm := aemeasurable_chartKappa F hV.continuous x₀
  have hψ0 : ∀ z, z ∉ φ.target → ψ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hψT h))
  have hdψ0 : ∀ z, z ∉ φ.target → fderiv ℝ ψ z = 0 := fun z hz ↦ by
    have hev := notMem_tsupport_iff_eventuallyEq.1 (fun h ↦ hz (hψT h))
    rw [hev.fderiv_eq]; simp
  set θ₂ : F → ℝ := fun z ↦ fderiv ℝ ψ z w / chartKappa F V x₀ z with hθ₂
  set θ₁ : F → F := fun z ↦ (ψ z / chartKappa F V x₀ z) • w with hθ₁
  have hθ₂m := memLp_chartNu_test_scalar F hV hμ x₀ hψ hψc hψT w
  have hθ₁m := memLp_chartNu_test_vector F hV hμ x₀ hψ hψc hψT w
  have hA := tendsto_integral_inner_of_tendsto θ₂ hθ₂m _ _ hs
  have hB := tendsto_integral_inner_of_tendsto θ₁ hθ₁m _ _ hG
  have scalarPairing (f : F → ℝ) :
      ∫ z, inner ℝ (θ₂ z) (f z) ∂(chartNu F V x₀) = ∫ z, f z * fderiv ℝ ψ z w := by
    rw [integral_chartNu_eq F x₀ _ hκm,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target)
        (f := fun z ↦ f z * fderiv ℝ ψ z w) (fun z hz ↦ by simp [hdψ0 z hz])]
    refine setIntegral_congr_fun hTm fun z hz ↦ ?_
    have := (chartKappa_pos F V x₀ hz).ne'
    simp only [hθ₂, RCLike.inner_apply, conj_trivial]
    field_simp
  have vectorPairing (g : F → F) :
      ∫ z, inner ℝ (θ₁ z) (g z) ∂(chartNu F V x₀) = ∫ z, inner ℝ (g z) w * ψ z := by
    rw [integral_chartNu_eq F x₀ _ hκm,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target)
        (f := fun z ↦ inner ℝ (g z) w * ψ z) (fun z hz ↦ by simp [hψ0 z hz])]
    refine setIntegral_congr_fun hTm fun z hz ↦ ?_
    have := (chartKappa_pos F V x₀ hz).ne'
    simp only [hθ₁, inner_smul_left, conj_trivial]
    rw [real_inner_comm]
    field_simp
  have pairingCongr {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {f g : F → E} (h : f =ᵐ[chartNu F V x₀] g) (θ : F → E) :
      ∫ z, inner ℝ (θ z) (f z) ∂(chartNu F V x₀) =
        ∫ z, inner ℝ (θ z) (g z) ∂(chartNu F V x₀) :=
    integral_congr_ae (h.mono fun z hz ↦ congrArg (inner ℝ (θ z)) hz)
  have integrationByParts (n : ℕ) :
      ∫ z, inner ℝ (θ₂ z) (testPullLp F hV hμ x₀ (a n) z) ∂(chartNu F V x₀) =
        -∫ z, inner ℝ (θ₁ z) (gradLp F hV hμ x₀ (a n) z) ∂(chartNu F V x₀) := by
    rw [pairingCongr (coeFn_testPullLp F hV hμ x₀ (a n)) θ₂,
      pairingCongr (coeFn_gradLp F hV hμ x₀ (a n)) θ₁, scalarPairing, vectorPairing]
    exact integral_ibp_chart F x₀ (a n).property.1 hψ hψc hψT w
  have hlim := tendsto_nhds_unique hA (hB.neg.congr fun n ↦ (integrationByParts n).symm)
  rw [pairingCongr (coeFn_lpPullLp F hV hμ x₀ u) θ₂, scalarPairing, vectorPairing] at hlim
  exact hlim

/-- A function in the closed Friedrichs form domain has a weak gradient in each preferred chart. -/
theorem exists_chart_weak_gradient {u : M →₂[μ] ℝ}
    (hu : u ∈ (diffFormData F hV hμ).Q) :
    ∃ gradient : Lp F 2 (chartNu F V x₀),
      ∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (chartAt F x₀).target → ∀ w : F,
        ∫ z, (u : M → ℝ) ((chartAt F x₀).symm z) * fderiv ℝ ψ z w =
          -∫ z, inner ℝ (gradient z) w * ψ z := by
  obtain ⟨a, gradient, -, -, hgradient, hscalar⟩ := exists_gradient_limit F hV hμ x₀ hu
  exact ⟨gradient, weak_gradient_identity_of_limit F hV hμ x₀ a gradient hgradient hscalar⟩

end WeakGradLimit

end CutoffRigidity.Riemann.Diff
