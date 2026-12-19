/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedKernelGraphConstruction
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricAdjointKernel
public import LeanPool.AtiyahSinger.Analysis.IndexIntertwining

/-!
# Indices of four joint Green kernels

The four coefficient kernel equivalences and their adjoints identify the finite graded index
with the difference of the associated coefficient operator indices. These lemmas use the
prescribed native models and preserve the two product-kernel formulas.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

private theorem finrank_comap_prod_of_equiv {W X Y : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : W ≃ₗ[ℂ] X × Y)
    (A : Submodule ℂ X) (B : Submodule ℂ Y)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] :
    Module.finrank ℂ ((A.prod B).comap e.toLinearMap) =
      Module.finrank ℂ A + Module.finrank ℂ B := by
  let p := (LinearEquiv.ofSubmodule' e (A.prod B)).trans (Submodule.prodEquiv A B)
  simpa only [Module.finrank_prod] using p.finrank_eq

private theorem fourJointKernelIndex_eq {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    {μ : Measure Base} [IsSmoothPositiveMeasure (n := n) μ]
    {η : Measure Total} [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ D₀ D₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ b, AddCommGroup (C₀ b)] [∀ b, Module ℂ (C₀ b)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ b, AddCommGroup (C₁ b)] [∀ b, Module ℂ (C₁ b)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ b, AddCommGroup (D₀ b)] [∀ b, Module ℂ (D₀ b)]
    [TopologicalSpace (TotalSpace Unit D₀)]
    [∀ b, AddCommGroup (D₁ b)] [∀ b, Module ℂ (D₁ b)]
    [TopologicalSpace (TotalSpace Unit D₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    {AT : SmoothComplexBundleAtlas (n := m) F₀} {AU : SmoothComplexBundleAtlas (n := m) F₁}
    {AT' : SmoothComplexBundleAtlas (n := m) F₂} {AU' : SmoothComplexBundleAtlas (n := m) F₃}
    {AC : SmoothComplexBundleAtlas (n := n) C₀} {AC' : SmoothComplexBundleAtlas (n := n) C₁}
    {AK₀ : SmoothComplexBundleAtlas (n := n) D₀} {AK₁ : SmoothComplexBundleAtlas (n := n) D₁}
    {V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections}
    {V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections}
    {Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections}
    {Pc : AtlasPseudodifferentialOperator AC AC' 1}
    {Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1}
    {eval : Evaluation → Prop}
    {eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop}
    {eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop}
    {evalPlus : EvaluationPlus → Prop}
    {evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop}
    {evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop}
    {l₀ : ContinuousHermitianMetric F₀} {l₁ : ContinuousHermitianMetric F₁}
    {l₂ : ContinuousHermitianMetric F₂} {l₃ : ContinuousHermitianMetric F₃}
    {d₀ : ContinuousHermitianMetric D₀} {d₁ : ContinuousHermitianMetric D₁}
    {c₀ : ContinuousHermitianMetric C₀} {c₁ : ContinuousHermitianMetric C₁}
    {modelD₀ : NativeGreenMetricModel AK₀ d₀} {modelD₁ : NativeGreenMetricModel AK₁ d₁}
    {modelC₀ : NativeGreenMetricModel AC c₀} {modelC₁ : NativeGreenMetricModel AC' c₁}
    {model₀ : NativeGreenMetricModel AT l₀} {model₁ : NativeGreenMetricModel AU l₁}
    {model₂ : NativeGreenMetricModel AT' l₂} {model₃ : NativeGreenMetricModel AU' l₃} :
    let ND₀ := modelD₀.bundle
    let ND₁ := modelD₁.bundle
    let NC₀ := modelC₀.bundle
    let NC₁ := modelC₁.bundle
    let N₀ := model₀.bundle
    let N₁ := model₁.bundle
    let N₂ := model₂.bundle
    let N₃ := model₃.bundle
    let _kD₀ := modelD₀.metric
    let _kD₁ := modelD₁.metric
    let _kC₀ := modelC₀.metric
    let _kC₁ := modelC₁.metric
    let k₀ := model₀.metric
    let k₁ := model₁.metric
    let k₂ := model₂.metric
    let k₃ := model₃.metric
    letI := modelTopology (EuclideanSpace ℂ (Fin ND₀.rank)) ND₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin ND₁.rank)) ND₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
    ∀ {R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)}
      {R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)},
      ∀ (L : WithLp 2 (k₀.L2SectionSpace η × k₃.L2SectionSpace η) →ₗ.[ℂ]
          WithLp 2 (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
        (La : WithLp 2 (k₁.L2SectionSpace η × k₂.L2SectionSpace η) →ₗ.[ℂ]
          WithLp 2 (k₀.L2SectionSpace η × k₃.L2SectionSpace η)),
        L.ker = (R₀₀.ker.prod R₁₁.ker).comap
          (WithLp.prodContinuousLinearEquiv 2 ℂ
            (k₀.L2SectionSpace η) (k₃.L2SectionSpace η)).toLinearMap →
        La.ker = (R₁₀.ker.prod R₀₁.ker).comap
          (WithLp.prodContinuousLinearEquiv 2 ℂ
            (k₁.L2SectionSpace η) (k₂.L2SectionSpace η)).toLinearMap →
        HasFourJointGreenKernelData μ η AT AU AT' AU' AC AC' AK₀ AK₁
          V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
          l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁ modelD₀ modelD₁ modelC₀ modelC₁
          model₀ model₁ model₂ model₃ R₀₀ R₁₁ R₁₀ R₀₁ →
        (Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker =
          Pcp.toLinearMap.index - Pc.toLinearMap.index := by
  intro ND₀ ND₁ NC₀ NC₁ N₀ N₁ N₂ N₃ kD₀ kD₁ kC₀ kC₁ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin ND₀.rank)) ND₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin ND₁.rank)) ND₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro R₀ R₁ R₁₀ R₀₁ L La hLker hLaker hfour
  let Even := WithLp 2 (k₀.L2SectionSpace η × k₃.L2SectionSpace η)
  let Odd := WithLp 2 (k₁.L2SectionSpace η × k₂.L2SectionSpace η)
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ (k₀.L2SectionSpace η) (k₃.L2SectionSpace η)
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ (k₁.L2SectionSpace η) (k₂.L2SectionSpace η)
  let SD₀ := SmoothAtlasNativeComparison.sectionEquiv AK₀ ND₀ modelD₀.comparison
  let SD₁ := SmoothAtlasNativeComparison.sectionEquiv AK₁ ND₁ modelD₁.comparison
  let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC NC₀ modelC₀.comparison
  let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC' NC₁ modelC₁.comparison
  delta HasFourJointGreenKernelData at hfour
  obtain ⟨_, _, _, _, _, _, Pn, hPn, hPnEll, _, _, _, _, _, _, Pp, hPp, hPpEll,
    κ₀₀, κ₁₀, κ₀₁, κ₁₁, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hf₀₀, hf₁₀, hf₀₁, hf₁₁⟩ := hfour
  -- The original product-kernel equalities determine the two closed-kernel dimensions.
  let : FiniteDimensional ℂ R₀.ker := hf₀₀
  let : FiniteDimensional ℂ R₁₀.ker := hf₁₀
  let : FiniteDimensional ℂ R₀₁.ker := hf₀₁
  let : FiniteDimensional ℂ R₁.ker := hf₁₁
  have hLdim : Module.finrank ℂ L.ker =
      Module.finrank ℂ R₀.ker + Module.finrank ℂ R₁.ker :=
    (congrArg (fun K : Submodule ℂ Even ↦ Module.finrank ℂ K) hLker).trans
      (finrank_comap_prod_of_equiv cEven.toLinearEquiv R₀.ker R₁.ker)
  have hLadim : Module.finrank ℂ La.ker =
      Module.finrank ℂ R₁₀.ker + Module.finrank ℂ R₀₁.ker :=
    (congrArg (fun K : Submodule ℂ Odd ↦ Module.finrank ℂ K) hLaker).trans
      (finrank_comap_prod_of_equiv cOdd.toLinearEquiv R₁₀.ker R₀₁.ker)
  -- Parametrices identify each actual coefficient cokernel with its metric-adjoint kernel.
  obtain ⟨LD₀⟩ := nonempty_smoothBundlePresentation (n := n) (r := ND₀.rank) ND₀.Fiber
  obtain ⟨LD₁⟩ := nonempty_smoothBundlePresentation (n := n) (r := ND₁.rank) ND₁.Fiber
  obtain ⟨LC₀⟩ := nonempty_smoothBundlePresentation (n := n) (r := NC₀.rank) NC₀.Fiber
  obtain ⟨LC₁⟩ := nonempty_smoothBundlePresentation (n := n) (r := NC₁.rank) NC₁.Fiber
  obtain ⟨Gp, hGp⟩ := Pp.exists_parametrix_of_isElliptic hPpEll
  obtain ⟨Gn, hGn⟩ := Pn.exists_parametrix_of_isElliptic hPnEll
  have hPpIndex := Pp.index_eq_finrank_ker_sub_finrank_ker_metricFormalAdjoint
    kD₀ kD₁ LD₀ LD₁ Gp hGp
  have hPnIndex := Pn.index_eq_finrank_ker_sub_finrank_ker_metricFormalAdjoint
    kC₀ kC₁ LC₀ LC₁ Gn hGn
  -- The specified smooth conjugations recover the same associated coefficient maps.
  have hPcIndex : Pc.toLinearMap.index = Pn.toLinearMap.index :=
    index_eq_of_linearEquiv Pc.toLinearMap Pn.toLinearMap S₀ S₁ (fun u ↦ by
      rw [hPn]
      change S₁ (Pc.toLinearMap (S₀.symm (S₀ u))) = S₁ (Pc.toLinearMap u)
      rw [S₀.symm_apply_apply])
  have hPcpIndex : Pcp.toLinearMap.index = Pp.toLinearMap.index :=
    index_eq_of_linearEquiv Pcp.toLinearMap Pp.toLinearMap SD₀ SD₁ (fun u ↦ by
      rw [hPp]
      change SD₁ (Pcp.toLinearMap (SD₀.symm (SD₀ u))) = SD₁ (Pcp.toLinearMap u)
      rw [SD₀.symm_apply_apply])
  rw [hLdim, hLadim, Nat.cast_add, Nat.cast_add,
    ← κ₀₀.finrank_eq, ← κ₁₁.finrank_eq, ← κ₁₀.finrank_eq, ← κ₀₁.finrank_eq,
    hPcpIndex, hPcIndex, hPpIndex, hPnIndex]
  ring

/-- The coefficient models compute the index of the two prescribed graded maps. -/
theorem HasNativeGradedCoefficientGreenRealization.index_eq {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    {μ : Measure Base} [IsSmoothPositiveMeasure (n := n) μ]
    {η : Measure Total} [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ D₀ D₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ b, AddCommGroup (C₀ b)] [∀ b, Module ℂ (C₀ b)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ b, AddCommGroup (C₁ b)] [∀ b, Module ℂ (C₁ b)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ b, AddCommGroup (D₀ b)] [∀ b, Module ℂ (D₀ b)]
    [TopologicalSpace (TotalSpace Unit D₀)]
    [∀ b, AddCommGroup (D₁ b)] [∀ b, Module ℂ (D₁ b)]
    [TopologicalSpace (TotalSpace Unit D₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    {AT : SmoothComplexBundleAtlas (n := m) F₀} {AU : SmoothComplexBundleAtlas (n := m) F₁}
    {AT' : SmoothComplexBundleAtlas (n := m) F₂} {AU' : SmoothComplexBundleAtlas (n := m) F₃}
    {AC : SmoothComplexBundleAtlas (n := n) C₀} {AC' : SmoothComplexBundleAtlas (n := n) C₁}
    {AK₀ : SmoothComplexBundleAtlas (n := n) D₀} {AK₁ : SmoothComplexBundleAtlas (n := n) D₁}
    {V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections}
    {V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections}
    {Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections}
    {Pc : AtlasPseudodifferentialOperator AC AC' 1}
    {Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1}
    {eval : Evaluation → Prop}
    {eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop}
    {eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop}
    {evalPlus : EvaluationPlus → Prop}
    {evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop}
    {evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop}
    {rankC₀ rankC₁ rankD₀ rankD₁ : ℕ}
    {gramC₀ : ContinuousHermitianMetric C₀ → Prop} {gramC₁ : ContinuousHermitianMetric C₁ → Prop}
    {gramD₀ : ContinuousHermitianMetric D₀ → Prop} {gramD₁ : ContinuousHermitianMetric D₁ → Prop}
    {l₀ : ContinuousHermitianMetric F₀} {l₁ : ContinuousHermitianMetric F₁}
    {l₂ : ContinuousHermitianMetric F₂} {l₃ : ContinuousHermitianMetric F₃}
    {rank₀ rank₁ rank₂ rank₃ : ℕ}
    {model₀ : NativeAtlasMetricModel AT l₀ rank₀} {model₁ : NativeAtlasMetricModel AU l₁ rank₁}
    {model₂ : NativeAtlasMetricModel AT' l₂ rank₂} {model₃ : NativeAtlasMetricModel AU' l₃ rank₃} :
    let k₀ := model₀.metric
    let k₁ := model₁.metric
    let k₂ := model₂.metric
    let k₃ := model₃.metric
    ∀ {R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)}
      {R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)},
      ∀ (L : WithLp 2 (k₀.L2SectionSpace η × k₃.L2SectionSpace η) →ₗ.[ℂ]
          WithLp 2 (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
        (La : WithLp 2 (k₁.L2SectionSpace η × k₂.L2SectionSpace η) →ₗ.[ℂ]
          WithLp 2 (k₀.L2SectionSpace η × k₃.L2SectionSpace η)),
        L.ker = (R₀₀.ker.prod R₁₁.ker).comap
          (WithLp.prodContinuousLinearEquiv 2 ℂ
            (k₀.L2SectionSpace η) (k₃.L2SectionSpace η)).toLinearMap →
        La.ker = (R₁₀.ker.prod R₀₁.ker).comap
          (WithLp.prodContinuousLinearEquiv 2 ℂ
            (k₁.L2SectionSpace η) (k₂.L2SectionSpace η)).toLinearMap →
        ∀ {conclusion : Prop},
        HasNativeGradedCoefficientGreenRealization μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        rankC₀ rankC₁ rankD₀ rankD₁ gramC₀ gramC₁ gramD₀ gramD₁
        l₀ l₁ l₂ l₃ model₀ model₁ model₂ model₃ R₀₀ R₁₁ R₁₀ R₀₁ conclusion →
        (Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker =
          Pcp.toLinearMap.index - Pc.toLinearMap.index := by
  intro k₀ k₁ k₂ k₃ R₀₀ R₁₁ R₁₀ R₀₁ L La hLker hLaker conclusion h
  simp only [HasNativeGradedCoefficientGreenRealization, HasGradedCoefficientMetricModels] at h
  obtain ⟨d₀, d₁, c₀, c₁, nativeD₀, nativeD₁, nativeC₀, nativeC₁,
    _, _, _, _, _, _, _, _, hfour, _⟩ := h
  exact fourJointKernelIndex_eq (μ := μ) (η := η)
    (AT := AT) (AU := AU) (AT' := AT') (AU' := AU')
    (AC := AC) (AC' := AC') (AK₀ := AK₀) (AK₁ := AK₁)
    (V := V) (V' := V') (Va := Va) (Va' := Va') (Pc := Pc) (Pcp := Pcp)
    (eval := eval) (eval₀ := eval₀) (eval₁ := eval₁)
    (evalPlus := evalPlus) (evalPlus₀ := evalPlus₀) (evalPlus₁ := evalPlus₁)
    (l₀ := l₀) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
    (d₀ := d₀) (d₁ := d₁) (c₀ := c₀) (c₁ := c₁)
    (modelD₀ := nativeD₀.toGreen) (modelD₁ := nativeD₁.toGreen)
    (modelC₀ := nativeC₀.toGreen) (modelC₁ := nativeC₁.toGreen)
    (model₀ := model₀.toGreen) (model₁ := model₁.toGreen)
    (model₂ := model₂.toGreen) (model₃ := model₃.toGreen)
    (R₀₀ := R₀₀) (R₁₁ := R₁₁) (R₁₀ := R₁₀) (R₀₁ := R₀₁) L La hLker hLaker hfour

/-- Retain the additional conclusion supplied by the same coefficient witnesses. -/
theorem HasNativeGradedCoefficientGreenRealization.conclusion {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    {μ : Measure Base} [IsSmoothPositiveMeasure (n := n) μ]
    {η : Measure Total} [IsSmoothPositiveMeasure (n := m) η]
    {C₀ C₁ D₀ D₁ : Base → Type*} {F₀ F₁ F₂ F₃ : Total → Type*}
    [∀ b, AddCommGroup (C₀ b)] [∀ b, Module ℂ (C₀ b)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ b, AddCommGroup (C₁ b)] [∀ b, Module ℂ (C₁ b)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ b, AddCommGroup (D₀ b)] [∀ b, Module ℂ (D₀ b)]
    [TopologicalSpace (TotalSpace Unit D₀)]
    [∀ b, AddCommGroup (D₁ b)] [∀ b, Module ℂ (D₁ b)]
    [TopologicalSpace (TotalSpace Unit D₁)]
    [∀ z, AddCommGroup (F₀ z)] [∀ z, Module ℂ (F₀ z)]
    [TopologicalSpace (TotalSpace Unit F₀)]
    [∀ z, AddCommGroup (F₁ z)] [∀ z, Module ℂ (F₁ z)]
    [TopologicalSpace (TotalSpace Unit F₁)]
    [∀ z, AddCommGroup (F₂ z)] [∀ z, Module ℂ (F₂ z)]
    [TopologicalSpace (TotalSpace Unit F₂)]
    [∀ z, AddCommGroup (F₃ z)] [∀ z, Module ℂ (F₃ z)]
    [TopologicalSpace (TotalSpace Unit F₃)]
    {AT : SmoothComplexBundleAtlas (n := m) F₀} {AU : SmoothComplexBundleAtlas (n := m) F₁}
    {AT' : SmoothComplexBundleAtlas (n := m) F₂} {AU' : SmoothComplexBundleAtlas (n := m) F₃}
    {AC : SmoothComplexBundleAtlas (n := n) C₀} {AC' : SmoothComplexBundleAtlas (n := n) C₁}
    {AK₀ : SmoothComplexBundleAtlas (n := n) D₀} {AK₁ : SmoothComplexBundleAtlas (n := n) D₁}
    {V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections}
    {V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections}
    {Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections}
    {Pc : AtlasPseudodifferentialOperator AC AC' 1}
    {Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1}
    {eval : Evaluation → Prop}
    {eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop}
    {eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop}
    {evalPlus : EvaluationPlus → Prop}
    {evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop}
    {evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop}
    {rankC₀ rankC₁ rankD₀ rankD₁ : ℕ}
    {gramC₀ : ContinuousHermitianMetric C₀ → Prop} {gramC₁ : ContinuousHermitianMetric C₁ → Prop}
    {gramD₀ : ContinuousHermitianMetric D₀ → Prop} {gramD₁ : ContinuousHermitianMetric D₁ → Prop}
    {l₀ : ContinuousHermitianMetric F₀} {l₁ : ContinuousHermitianMetric F₁}
    {l₂ : ContinuousHermitianMetric F₂} {l₃ : ContinuousHermitianMetric F₃}
    {rank₀ rank₁ rank₂ rank₃ : ℕ}
    {model₀ : NativeAtlasMetricModel AT l₀ rank₀} {model₁ : NativeAtlasMetricModel AU l₁ rank₁}
    {model₂ : NativeAtlasMetricModel AT' l₂ rank₂} {model₃ : NativeAtlasMetricModel AU' l₃ rank₃} :
    let k₀ := model₀.metric
    let k₁ := model₁.metric
    let k₂ := model₂.metric
    let k₃ := model₃.metric
    ∀ {R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)}
      {R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)},
      ∀ {conclusion : Prop},
        HasNativeGradedCoefficientGreenRealization μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        rankC₀ rankC₁ rankD₀ rankD₁ gramC₀ gramC₁ gramD₀ gramD₁
        l₀ l₁ l₂ l₃ model₀ model₁ model₂ model₃ R₀₀ R₁₁ R₁₀ R₀₁ conclusion → conclusion := by
  intro k₀ k₁ k₂ k₃ R₀₀ R₁₁ R₁₀ R₀₁ conclusion h
  simp only [HasNativeGradedCoefficientGreenRealization, HasGradedCoefficientMetricModels] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hconclusion⟩ := h
  exact hconclusion

end AtiyahSinger
