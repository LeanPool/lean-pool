/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Adapted from DiffChart3 and DiffChart5 in the upstream project.

module

public import LeanPool.CutoffRigidity.Friedrichs.ChartRepresentatives
public import LeanPool.CutoffRigidity.Friedrichs.ChartTestPairing
public import LeanPool.CutoffRigidity.Friedrichs.ChartWeakGradient

/-! # The weak elliptic equation in preferred coordinates -/

@[expose] public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace CutoffRigidity.Riemann.Diff

open CutCur

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V) (center : M)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A function in weighted chart `Lᵖ` is in Lebesgue `Lᵖ` on every compact subset
of the preferred chart target. This applies in particular to the weak gradient. -/
theorem memLp_chartNu_restrict {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : F → E} (hf : MemLp f p (chartNu F V center)) {K : Set F} (hK : IsCompact K)
    (hKT : K ⊆ (chartAt F center).target) (hcontinuous : Continuous V) :
    MemLp f p (volume.restrict K) := by
  obtain ⟨scale, hfinite, hle⟩ := restrict_le_smul_withDensity_of_continuousOn volume hK hKT
    (continuousOn_chartKappa F hcontinuous center) (fun _ hz ↦ chartKappa_pos F V center hz)
  exact MemLp.of_measure_le_smul hfinite hle hf

private noncomputable def energyTest (ψ : F → ℝ) (z : F) : F :=
  (chartKappa F V center z)⁻¹ • weightedChartCoeff F V center z (gradient ψ z)

include hV hμ in
private theorem memLp_energyTest {ψ : F → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (hsupport : tsupport ψ ⊆ (chartAt F center).target) :
    MemLp (energyTest F (V := V) center ψ) 2 (chartNu F V center) := by
  refine memLp_chartNu_of_continuousOn F hV hμ center hcompact hsupport ?_ ?_
  · have hdensity := continuousOn_weightedChartDensity F hV.continuous center
    have hcoeff := (contDiffOn_chartCoeff F center).continuousOn
    have hgrad : Continuous (gradient ψ) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ F).symm.continuous.comp
        (hsmooth.continuous_fderiv (by simp))
    exact ((continuousOn_chartKappa F hV.continuous center).inv₀
      (fun z hz ↦ (chartKappa_pos F V center hz).ne')).smul
        ((hdensity.smul hcoeff).clm_apply hgrad.continuousOn)
  · intro z _ hz
    have hzero : fderiv ℝ ψ z = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq]
      simp
    simp [energyTest, gradient, hzero]

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M] [BorelSpace M] in
private theorem energyTest_pairing {ψ : F → ℝ} (G : F → F) {z : F}
    (hz : z ∈ (chartAt F center).target) :
    chartKappa F V center z * inner ℝ (energyTest F (V := V) center ψ z) (G z) =
      inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z) := by
  have htarget : z ∈ (extChartAt 𝓘(ℝ, F) center).target := by
    simpa [extChartAt, OpenPartialHomeomorph.extend] using hz
  have hne := (chartKappa_pos F V center hz).ne'
  simp only [energyTest, weightedChartCoeff, smul_apply, real_inner_smul_left]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, real_inner_comm,
    chartCoeff_symm F center htarget]

include hV in
omit [MeasurableSpace M] [BorelSpace M] in
private theorem integral_energyTest {ψ : F → ℝ} (G : F → F) :
    ∫ z, inner ℝ (energyTest F (V := V) center ψ z) (G z) ∂(chartNu F V center) =
      ∫ z in (chartAt F center).target,
        inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z) := by
  rw [integral_chartNu_eq F center _ (aemeasurable_chartKappa F hV.continuous center)]
  exact setIntegral_congr_fun (chartAt F center).open_target.measurableSet
    (fun z hz ↦ energyTest_pairing F center G hz)

include hV hμ in
private theorem energy_pairing_of_chart_limit
    (a : ℕ → testSub F M) (G : Lp F 2 (chartNu F V center))
    (hG : Tendsto (fun n ↦ gradLp F hV hμ center (a n)) atTop (𝓝 G))
    (x : (diffFormData F hV hμ).K)
    (hx : Tendsto (fun n ↦ ((show (diffFormData F hV hμ).Dom from
      ⟨testToL2 F μ (a n), a n, rfl⟩) : (diffFormData F hV hμ).K)) atTop (𝓝 x))
    {ψ : F → ℝ} (hsmooth : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    (hsupport : tsupport ψ ⊆ (chartAt F center).target) :
    let S := diffFormData F hV hμ
    let b : S.Dom := ⟨testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport), _, rfl⟩
    S.E (S.qEquiv x) ⟨S.emb b, S.emb_mem_Q b⟩ =
      ∫ z in (chartAt F center).target,
        inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z) := by
  let S := diffFormData F hV hμ
  let core (b : testSub F M) : S.Dom := ⟨testToL2 F μ b, b, rfl⟩
  let b := core (chartTestFn F center hsmooth hcompact hsupport)
  change S.E (S.qEquiv x) ⟨S.emb b, S.emb_mem_Q b⟩ = _
  have hqb : S.qEquiv (b : S.K) = ⟨S.emb b, S.emb_mem_Q b⟩ :=
    Subtype.ext (S.ι_coe b)
  have henergy : Tendsto (fun n ↦ S.E (S.qEquiv (core (a n) : S.K))
      ⟨S.emb b, S.emb_mem_Q b⟩) atTop (𝓝 (S.E (S.qEquiv x) ⟨S.emb b, S.emb_mem_Q b⟩)) := by
    simp only [← hqb, S.E_eq]
    exact (hx.inner tendsto_const_nhds).sub
      (((S.ι.continuous.tendsto x).comp hx).inner tendsto_const_nhds)
  have htest := memLp_energyTest F hV hμ center hsmooth hcompact hsupport
  rw [← integral_energyTest F hV center (G : F → F)]
  refine tendsto_nhds_unique henergy
    ((tendsto_integral_inner_of_tendsto _ htest _ G hG).congr fun n ↦ ?_)
  have hpair : ∫ z, inner ℝ (energyTest F (V := V) center ψ z)
      (gradLp F hV hμ center (a n) z) ∂(chartNu F V center) =
      ∫ z, inner ℝ (energyTest F (V := V) center ψ z)
        (chartGrad F center (a n : M → ℝ) z) ∂(chartNu F V center) :=
    integral_congr_ae ((coeFn_gradLp F hV hμ center (a n)).mono
      fun z hz ↦ congrArg (inner ℝ (energyTest F (V := V) center ψ z)) hz)
  rw [hpair, integral_energyTest F hV center]
  have hqa : S.qEquiv (core (a n) : S.K) =
      ⟨S.emb (core (a n)), S.emb_mem_Q (core (a n))⟩ :=
    Subtype.ext (S.ι_coe (core (a n)))
  rw [hqa, S.E_emb]
  exact (coreEnergy_chartTestFn F center hV hμ (a n) hsmooth hcompact hsupport).symm

include hV hμ in
/-- The same coordinate gradient witnesses the weak derivative and represents the closed
Friedrichs energy against every compactly supported smooth chart test. -/
theorem exists_chart_weak_gradient_pairing {u : M →₂[μ] ℝ}
    (hu : u ∈ (diffFormData F hV hμ).Q) :
    ∃ G : Lp F 2 (chartNu F V center),
      (∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (chartAt F center).target → ∀ w : F,
        ∫ z, (u : M → ℝ) ((chartAt F center).symm z) * fderiv ℝ ψ z w =
          -∫ z, inner ℝ (G z) w * ψ z) ∧
      ∀ {ψ : F → ℝ} (hsmooth : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
        (hsupport : tsupport ψ ⊆ (chartAt F center).target),
        let S := diffFormData F hV hμ
        let b : S.Dom := ⟨testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport), _, rfl⟩
        S.E ⟨u, hu⟩ ⟨S.emb b, S.emb_mem_Q b⟩ =
          ∫ z in (chartAt F center).target,
            inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z) := by
  obtain ⟨a, G, -, ⟨x, hxu, hx⟩, hG, hscalar⟩ := exists_gradient_limit F hV hμ center hu
  refine ⟨G, weak_gradient_identity_of_limit F hV hμ center a G hG hscalar, ?_⟩
  intro ψ hsmooth hcompact hsupport
  have hq : (diffFormData F hV hμ).qEquiv x = ⟨u, hu⟩ := Subtype.ext hxu
  simpa only [hq] using
    energy_pairing_of_chart_limit F hV hμ center a G hG x hx hsmooth hcompact hsupport

include hV hμ in
/-- A closed-form solution with right-hand side `g` satisfies the weighted divergence-form
equation in every preferred chart. The right-hand side may use any measurable representative. -/
theorem chart_weak_equation {u : M →₂[μ] ℝ} (hu : u ∈ (diffFormData F hV hμ).Q)
    {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ) (hmeas : Measurable representative)
    (hrep : (g : M → ℝ) =ᵐ[μ] representative)
    (hweak : ∀ b : (diffFormData F hV hμ).Q,
      (diffFormData F hV hμ).E ⟨u, hu⟩ b + lam * inner ℝ u (b : M →₂[μ] ℝ) =
      inner ℝ g (b : M →₂[μ] ℝ)) :
    ∃ G : Lp F 2 (chartNu F V center),
      (∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (chartAt F center).target → ∀ w : F,
        ∫ z, (u : M → ℝ) ((chartAt F center).symm z) * fderiv ℝ ψ z w =
          -∫ z, inner ℝ (G z) w * ψ z) ∧
      ∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ (chartAt F center).target →
        (∫ z in (chartAt F center).target,
          inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z)) +
          lam * (∫ z in (chartAt F center).target,
            weightedChartDensity F V center z *
              ((u : M → ℝ) ((chartAt F center).symm z) * ψ z)) =
          ∫ z in (chartAt F center).target,
            weightedChartDensity F V center z *
              (representative ((chartAt F center).symm z) * ψ z) := by
  obtain ⟨G, hgradient, henergy⟩ := exists_chart_weak_gradient_pairing F hV hμ center hu
  refine ⟨G, hgradient, fun {_} hsmooth hcompact hsupport ↦ ?_⟩
  let S := diffFormData F hV hμ
  let b : S.Dom := ⟨testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport), _, rfl⟩
  have hequation := hweak ⟨S.emb b, S.emb_mem_Q b⟩
  rw [henergy hsmooth hcompact hsupport] at hequation
  change _ + lam * inner ℝ u (testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport)) =
    inner ℝ g (testToL2 F μ (chartTestFn F center hsmooth hcompact hsupport)) at hequation
  rw [inner_lp_chartTestFn F center hV.continuous hμ u (u : M → ℝ)
    (Lp.stronglyMeasurable u).measurable EventuallyEq.rfl hsmooth hcompact hsupport,
    inner_lp_chartTestFn F center hV.continuous hμ g representative hmeas hrep
      hsmooth hcompact hsupport] at hequation
  exact hequation

end CutoffRigidity.Riemann.Diff
