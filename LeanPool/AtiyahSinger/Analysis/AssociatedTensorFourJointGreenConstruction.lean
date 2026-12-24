/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorKernelPairGreenRealization

/-!
# The four prescribed associated joint kernels

Public module ID: M0144.

The sphere operator and its metric formal adjoint act in one supplied
associated four-corner square. Two Green constructions yield four closed-kernel
equivalences for the same two native coefficient PDOs. Output permutations
transport the opposite joint graphs while preserving their domains, kernels,
closed range and max-norm bounds. All upstairs and coefficient models remain
the supplied ones.
-/

@[expose] public noncomputable section



namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- The four coefficient-kernel equivalences and estimates in the prescribed joint graphs. -/
def HasFourJointGreenKernelData {n m : ℕ} {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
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
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (AK₀ : SmoothComplexBundleAtlas (n := n) D₀) (AK₁ : SmoothComplexBundleAtlas (n := n) D₁)
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop)
    (evalPlus : EvaluationPlus → Prop)
    (evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop)
    (evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop)
    (l₀ : ContinuousHermitianMetric F₀) (l₁ : ContinuousHermitianMetric F₁)
    (l₂ : ContinuousHermitianMetric F₂) (l₃ : ContinuousHermitianMetric F₃)
    (d₀ : ContinuousHermitianMetric D₀) (d₁ : ContinuousHermitianMetric D₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (modelD₀ : NativeGreenMetricModel AK₀ d₀) (modelD₁ : NativeGreenMetricModel AK₁ d₁)
    (modelC₀ : NativeGreenMetricModel AC c₀) (modelC₁ : NativeGreenMetricModel AC' c₁)
    (model₀ : NativeGreenMetricModel AT l₀) (model₁ : NativeGreenMetricModel AU l₁)
    (model₂ : NativeGreenMetricModel AT' l₂) (model₃ : NativeGreenMetricModel AU' l₃) :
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
    ∀ (_R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (_R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (_R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η))
      (_R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)), Prop := by
  intro ND₀ ND₁ NC₀ NC₁ N₀ N₁ N₂ N₃ kD₀ kD₁ kC₀ kC₁ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin ND₀.rank)) ND₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin ND₁.rank)) ND₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro R₀₀ R₁₁ R₁₀ R₀₁
  let SD₀ := SmoothAtlasNativeComparison.sectionEquiv AK₀ ND₀ modelD₀.comparison
  let SD₁ := SmoothAtlasNativeComparison.sectionEquiv AK₁ ND₁ modelD₁.comparison
  let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC NC₀ modelC₀.comparison
  let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC' NC₁ modelC₁.comparison
  let i₀ := model₀.toL2 η
  let i₁ := model₁.toL2 η
  let i₂ := model₂.toL2 η
  let i₃ := model₃.toL2 η
  exact
    ∃ ev : Evaluation,
      eval ev ∧
      ∃ (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va)
        (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va'),
        eval₀ ev Φ ∧
        eval₁ ev Ψ ∧
        ∃ Pn : PseudodifferentialOperator (n := n) (r := NC₀.rank) (q := NC₁.rank)
            NC₀.Fiber NC₁.Fiber μ 1,
          Pn.toLinearMap = S₁.toLinearMap.comp (Pc.toLinearMap.comp S₀.symm.toLinearMap) ∧
          Pn.IsElliptic ∧
          ∃ evp : EvaluationPlus,
            evalPlus evp ∧
            ∃ (Φp : AtlasCoefficientKernelEquiv AK₀ AT AT' V)
              (Ψp : AtlasCoefficientKernelEquiv AK₁ AU AU' V'),
              evalPlus₀ evp Φp ∧
              evalPlus₁ evp Ψp ∧
              ∃ Pp : PseudodifferentialOperator
                  (n := n) (r := ND₀.rank) (q := ND₁.rank) ND₀.Fiber ND₁.Fiber μ 1,
                Pp.toLinearMap =
                  SD₁.toLinearMap.comp (Pcp.toLinearMap.comp SD₀.symm.toLinearMap) ∧
                Pp.IsElliptic ∧
                ∃ (κ₀₀ : Pp.toLinearMap.ker ≃ₗ[ℂ] R₀₀.ker)
                  (κ₁₀ : (Pp.metricFormalAdjoint kD₀ kD₁).toLinearMap.ker ≃ₗ[ℂ] R₁₀.ker)
                  (κ₀₁ : Pn.toLinearMap.ker ≃ₗ[ℂ] R₀₁.ker)
                  (κ₁₁ : (Pn.metricFormalAdjoint kC₀ kC₁).toLinearMap.ker ≃ₗ[ℂ] R₁₁.ker),
                  (∀ u, (κ₀₀ u).val = i₀ (Φp (SD₀.symm u.val)).val) ∧
                  (∀ u, (κ₁₀ u).val = i₁ (Ψp (SD₁.symm u.val)).val) ∧
                  (∀ u, (κ₀₁ u).val = i₂ (Φ (S₀.symm u.val)).val) ∧
                  (∀ u, (κ₁₁ u).val = i₃ (Ψ (S₁.symm u.val)).val) ∧
                  ∃ c₀₀ c₁₀ c₀₁ c₁₁ : ℝ,
                    0 ≤ c₀₀ ∧ 0 ≤ c₁₀ ∧ 0 ≤ c₀₁ ∧ 0 ≤ c₁₁ ∧
                    (∀ u : R₀₀.domain,
                      (u : k₀.L2SectionSpace η) ∈ R₀₀.ker.orthogonal →
                      ‖(u : k₀.L2SectionSpace η)‖ ≤ c₀₀ * ‖R₀₀ u‖) ∧
                    (∀ u : R₁₀.domain,
                      (u : k₁.L2SectionSpace η) ∈ R₁₀.ker.orthogonal →
                      ‖(u : k₁.L2SectionSpace η)‖ ≤ c₁₀ * ‖R₁₀ u‖) ∧
                    (∀ u : R₀₁.domain,
                      (u : k₂.L2SectionSpace η) ∈ R₀₁.ker.orthogonal →
                      ‖(u : k₂.L2SectionSpace η)‖ ≤ c₀₁ * ‖R₀₁ u‖) ∧
                    (∀ u : R₁₁.domain,
                      (u : k₃.L2SectionSpace η) ∈ R₁₁.ker.orthogonal →
                      ‖(u : k₃.L2SectionSpace η)‖ ≤ c₁₁ * ‖R₁₁ u‖) ∧
                    IsClosed (R₀₀.toFun.range : Set
                      (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) ∧
                    IsClosed (R₁₀.toFun.range : Set
                      (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) ∧
                    IsClosed (R₀₁.toFun.range : Set
                      (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) ∧
                    IsClosed (R₁₁.toFun.range : Set
                      (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) ∧
                    FiniteDimensional ℂ R₀₀.ker ∧ FiniteDimensional ℂ R₁₀.ker ∧
                    FiniteDimensional ℂ R₀₁.ker ∧ FiniteDimensional ℂ R₁₁.ker

/-- Both sphere kernels use the same four native metric models and joint graphs. -/
def HasFourJointGreenMetricComparison {n m : ℕ} {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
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
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (AK₀ : SmoothComplexBundleAtlas (n := n) D₀) (AK₁ : SmoothComplexBundleAtlas (n := n) D₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (H₀ : AT.smoothSections →ₗ[ℂ] AU.smoothSections)
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (gramD₀ : ContinuousHermitianMetric D₀ → Prop) (gramD₁ : ContinuousHermitianMetric D₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop)
    (evalPlus : EvaluationPlus → Prop)
    (evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop)
    (evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop) : Prop :=
  ∀ (_Γ₀ : AtlasBundlePresentation AT) (_Γ₁ : AtlasBundlePresentation AU)
    (_Γ₂ : AtlasBundlePresentation AT') (_Γ₃ : AtlasBundlePresentation AU')
    (l₀ : ContinuousHermitianMetric F₀) (l₁ : ContinuousHermitianMetric F₁)
    (l₂ : ContinuousHermitianMetric F₂) (l₃ : ContinuousHermitianMetric F₃)
    (d₀ : ContinuousHermitianMetric D₀) (d₁ : ContinuousHermitianMetric D₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (modelD₀ : NativeGreenMetricModel AK₀ d₀) (modelD₁ : NativeGreenMetricModel AK₁ d₁)
    (modelC₀ : NativeGreenMetricModel AC c₀) (modelC₁ : NativeGreenMetricModel AC' c₁)
    (model₀ : NativeGreenMetricModel AT l₀) (model₁ : NativeGreenMetricModel AU l₁)
    (model₂ : NativeGreenMetricModel AT' l₂) (model₃ : NativeGreenMetricModel AU' l₃),
    let ND₀ := modelD₀.bundle
    let ND₁ := modelD₁.bundle
    let NC₀ := modelC₀.bundle
    let NC₁ := modelC₁.bundle
    let N₀ := model₀.bundle
    let N₁ := model₁.bundle
    let N₂ := model₂.bundle
    let N₃ := model₃.bundle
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
    AT.IsSmoothHermitianMetric l₀ → AU.IsSmoothHermitianMetric l₁ →
    AT'.IsSmoothHermitianMetric l₂ → AU'.IsSmoothHermitianMetric l₃ →
    paired₀ l₀ →
    paired₁ l₁ →
    paired₂ l₂ →
    paired₃ l₃ →
    gram₀ c₀ →
    gram₁ c₁ →
    gramD₀ d₀ →
    gramD₁ d₁ →
    ∀ (H₀a : AU.smoothSections →ₗ[ℂ] AT.smoothSections),
      (∀ u v, (∫ z, (l₁.toCore z).inner ((H₀ u).val z) (v.val z) ∂η) =
        ∫ z, (l₀.toCore z).inner (u.val z) ((H₀a v).val z) ∂η) →
    ∀ H₁a : AU'.smoothSections →ₗ[ℂ] AT'.smoothSections,
      (∀ u v, (∫ z, (l₃.toCore z).inner ((H u).val z) (v.val z) ∂η) =
        ∫ z, (l₂.toCore z).inner (u.val z) ((H₁a v).val z) ∂η) →
    let i₀ := model₀.toL2 η
    let i₁ := model₁.toL2 η
    let i₂ := model₂.toL2 η
    let i₃ := model₃.toL2 η
    ∀ (R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η))
      (R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)),
      R₀₀.graph = (i₀.prod ((i₁.comp H₀).prod (i₂.comp V))).range.topologicalClosure →
      R₁₁.graph = (i₃.prod ((i₁.comp Va').prod (i₂.comp H₁a))).range.topologicalClosure →
      R₁₀.graph = (i₁.prod ((i₀.comp H₀a).prod (i₃.comp V'))).range.topologicalClosure →
      R₀₁.graph = (i₂.prod ((i₀.comp Va).prod (i₃.comp H))).range.topologicalClosure →
      HasFourJointGreenKernelData μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁
        modelD₀ modelD₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
        R₀₀ R₁₁ R₁₀ R₀₁

private theorem fourJoint_output_swap {𝓧 : Type*} {𝓨 : Type*} {𝓩 : Type*}
    [NormedAddCommGroup 𝓧] [NormedSpace ℂ 𝓧]
    [NormedAddCommGroup 𝓨] [NormedSpace ℂ 𝓨]
    [NormedAddCommGroup 𝓩] [NormedSpace ℂ 𝓩]
    (M : Submodule ℂ (𝓧 × (𝓨 × 𝓩)))
    (R : 𝓧 →ₗ.[ℂ] (𝓨 × 𝓩))
    (hR : R.graph = M.topologicalClosure) :
    let swap := ContinuousLinearEquiv.prodComm ℂ 𝓨 𝓩
    let Rs := swap.toLinearMap.compPMap R
    let swapGraph := (ContinuousLinearEquiv.refl ℂ 𝓧).prodCongr swap
    Rs.graph = (M.map swapGraph.toLinearMap).topologicalClosure ∧ Rs.ker = R.ker ∧
      (∀ u : R.domain, ‖Rs u‖ = ‖R u‖) ∧
      (IsClosed (Rs.toFun.range : Set (𝓩 × 𝓨)) → IsClosed (R.toFun.range : Set (𝓨 × 𝓩))) := by
  intro swap Rs swapGraph
  have hRsmap : Rs.graph = R.graph.map swapGraph.toLinearMap := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, hRu⟩ := Rs.mem_graph_iff.mp hz
      exact ⟨(u.val, R u), R.mem_graph u, Prod.ext hu hRu⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu, hRu⟩ := R.mem_graph_iff.mp hz
      exact Rs.mem_graph_iff.mpr ⟨u, hu, congrArg swap hRu⟩
  have hRs : Rs.graph = (M.map swapGraph.toLinearMap).topologicalClosure := by
    rw [hRsmap, hR]
    ext z
    exact Set.ext_iff.mp
      (swapGraph.toHomeomorph.image_closure (M : Set (𝓧 × (𝓨 × 𝓩)))) z
  have hker : Rs.ker = R.ker := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hRu⟩ := Rs.mem_ker_iff.mp hx
      exact R.mem_ker_iff.mpr ⟨u, hu, swap.injective (hRu.trans swap.map_zero.symm)⟩
    · intro hx
      obtain ⟨u, hu, hRu⟩ := R.mem_ker_iff.mp hx
      exact Rs.mem_ker_iff.mpr ⟨u, hu, (congrArg swap hRu).trans swap.map_zero⟩
  refine ⟨hRs, hker, ?_, ?_⟩
  · intro u
    change max ‖(R u).2‖ ‖(R u).1‖ = max ‖(R u).1‖ ‖(R u).2‖
    exact max_comm _ _
  · intro hclosed
    have hrange : Rs.toFun.range = R.toFun.range.map swap.toLinearMap :=
      LinearMap.range_comp _ _
    have himage := swap.symm.toHomeomorph.isClosedMap _ hclosed
    have heq : swap.symm '' (Rs.toFun.range : Set (𝓩 × 𝓨)) = R.toFun.range := by
      rw [hrange]
      ext y
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        change swap.symm (swap w) ∈ (R.toFun.range : Set (𝓨 × 𝓩))
        exact (swap.symm_apply_apply w).symm ▸ hw
      · intro hy
        exact ⟨swap y, ⟨y, hy, rfl⟩, swap.symm_apply_apply y⟩
    exact heq ▸ himage

private theorem HasFourJointGreenMetricComparison.of_comparisons {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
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
    (AT : SmoothComplexBundleAtlas (n := m) F₀) (AU : SmoothComplexBundleAtlas (n := m) F₁)
    (AT' : SmoothComplexBundleAtlas (n := m) F₂) (AU' : SmoothComplexBundleAtlas (n := m) F₃)
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (AK₀ : SmoothComplexBundleAtlas (n := n) D₀) (AK₁ : SmoothComplexBundleAtlas (n := n) D₁)
    (H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (H₀ : AT.smoothSections →ₗ[ℂ] AU.smoothSections)
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections)
    (Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections)
    (Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1)
    (Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1)
    (paired₀ : ContinuousHermitianMetric F₀ → Prop) (paired₁ : ContinuousHermitianMetric F₁ → Prop)
    (paired₂ : ContinuousHermitianMetric F₂ → Prop) (paired₃ : ContinuousHermitianMetric F₃ → Prop)
    (gram₀ : ContinuousHermitianMetric C₀ → Prop) (gram₁ : ContinuousHermitianMetric C₁ → Prop)
    (gramD₀ : ContinuousHermitianMetric D₀ → Prop) (gramD₁ : ContinuousHermitianMetric D₁ → Prop)
    (eval : Evaluation → Prop)
    (eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop)
    (eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop)
    (evalPlus : EvaluationPlus → Prop)
    (evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop)
    (evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop)
    (minus : HasPairedGreenMetricComparison μ η AT AU AT' AU' AC AC' H Va Va' Pc
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ eval eval₀ eval₁)
    (plus : HasPairedGreenMetricComparison μ η AT' AU' AT AU AK₀ AK₁ H₀ V V' Pcp
      paired₂ paired₃ paired₀ paired₁ gramD₀ gramD₁ evalPlus evalPlus₀ evalPlus₁) :
    HasFourJointGreenMetricComparison μ η AT AU AT' AU' AC AC' AK₀ AK₁ H H₀ V V' Va Va' Pc Pcp
      paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ gramD₀ gramD₁
      eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁ := by
  classical
  -- Output permutation transports the graph, preserving the kernel, norm and closed range.
  intro Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁
    modelD₀ modelD₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
    ND₀ ND₁ NC₀ NC₁ N₀ N₁ N₂ N₃ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin ND₀.rank)) ND₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin ND₁.rank)) ND₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro hl₀ hl₁ hl₂ hl₃ hpure₀ hpure₁ hpure₂ hpure₃ hgram₀ hgram₁ hgramD₀ hgramD₁
    H₀a hH₀a H₁a hH₁a i₀ i₁ i₂ i₃
    R₀₀ R₁₁ R₁₀ R₀₁ hR₀₀ hR₁₁ hR₁₀ hR₀₁
  -- Only the opposite output order changes; both actual source domains remain fixed.
  let swap := ContinuousLinearEquiv.prodComm ℂ (k₀.L2SectionSpace η) (k₃.L2SectionSpace η)
  let R₀₁s := swap.toLinearMap.compPMap R₀₁
  let R₁₀s := swap.toLinearMap.compPMap R₁₀
  have hswap₀₁ :=
    fourJoint_output_swap (𝓧 := k₂.L2SectionSpace η) (𝓨 := k₀.L2SectionSpace η)
      (𝓩 := k₃.L2SectionSpace η)
      (i₂.prod ((i₀.comp Va).prod (i₃.comp H))).range R₀₁ hR₀₁
  have hR₀₁map := hswap₀₁.1
  have hK₀₁s := hswap₀₁.2.1
  have hN₀₁s := hswap₀₁.2.2.1
  have hC₀₁s := hswap₀₁.2.2.2
  have hswap₁₀ :=
    fourJoint_output_swap (𝓧 := k₁.L2SectionSpace η) (𝓨 := k₀.L2SectionSpace η)
      (𝓩 := k₃.L2SectionSpace η)
      (i₁.prod ((i₀.comp H₀a).prod (i₃.comp V'))).range R₁₀ hR₁₀
  have hR₁₀map := hswap₁₀.1
  have hK₁₀s := hswap₁₀.2.1
  have hN₁₀s := hswap₁₀.2.2.1
  have hC₁₀s := hswap₁₀.2.2.2
  have hR₀₁s : R₀₁s.graph =
      (i₂.prod ((i₃.comp H).prod (i₀.comp Va))).range.topologicalClosure := by
    let swapGraph := (ContinuousLinearEquiv.refl ℂ (k₂.L2SectionSpace η)).prodCongr swap
    let gSmooth := i₂.prod ((i₀.comp Va).prod (i₃.comp H))
    let gSwapped := i₂.prod ((i₃.comp H).prod (i₀.comp Va))
    have hcomp : swapGraph.toLinearMap.comp gSmooth = gSwapped := by
      apply LinearMap.ext
      intro u
      rfl
    exact hR₀₁map.trans (congrArg Submodule.topologicalClosure
      ((LinearMap.range_comp gSmooth swapGraph.toLinearMap).symm.trans
        (congrArg LinearMap.range hcomp)))
  have hR₁₀s : R₁₀s.graph =
      (i₁.prod ((i₃.comp V').prod (i₀.comp H₀a))).range.topologicalClosure := by
    let swapGraph := (ContinuousLinearEquiv.refl ℂ (k₁.L2SectionSpace η)).prodCongr swap
    let gSmooth := i₁.prod ((i₀.comp H₀a).prod (i₃.comp V'))
    let gSwapped := i₁.prod ((i₃.comp V').prod (i₀.comp H₀a))
    have hcomp : swapGraph.toLinearMap.comp gSmooth = gSwapped := by
      apply LinearMap.ext
      intro u
      rfl
    exact hR₁₀map.trans (congrArg Submodule.topologicalClosure
      ((LinearMap.range_comp gSmooth swapGraph.toLinearMap).symm.trans
        (congrArg LinearMap.range hcomp)))
  -- The sphere-adjoint kernel representation gives one coefficient model at corners 01 and 11.
  choose ev hev Φ Ψ hΦ hΨ Pn hPn hPnEll κ₀₁s κ₁₁ hκ₀₁s hκ₁₁
    c₀₁ c₁₁ hc₀₁ hc₁₁ hb₀₁s hb₁₁ hr₀₁s hr₁₁ hf₀₁s hf₁₁ using
    minus Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ c₀ c₁
      modelC₀ modelC₁ model₀ model₁ model₂ model₃
      hl₀ hl₁ hl₂ hl₃ hpure₀ hpure₁ hpure₂ hpure₃ hgram₀ hgram₁ H₁a hH₁a R₀₁s hR₀₁s R₁₁ hR₁₁
  -- The plus pair reverses the original sphere roles and reuses all four original models.
  choose evp hevp Φp Ψp hΦp hΨp Pp hPp hPpEll κ₀₀ κ₁₀s hκ₀₀ hκ₁₀s
    c₀₀ c₁₀ hc₀₀ hc₁₀ hb₀₀ hb₁₀s hr₀₀ hr₁₀s hf₀₀ hf₁₀s using
    plus Γ₂ Γ₃ Γ₀ Γ₁ l₂ l₃ l₀ l₁ d₀ d₁
      modelD₀ modelD₁ model₂ model₃ model₀ model₁
      hl₂ hl₃ hl₀ hl₁ hpure₂ hpure₃ hpure₀ hpure₁ hgramD₀ hgramD₁ H₀a hH₀a R₀₀ hR₀₀ R₁₀s hR₁₀s
  let κ₀₁ := κ₀₁s.trans (LinearEquiv.ofEq _ _ hK₀₁s)
  let κ₁₀ := κ₁₀s.trans (LinearEquiv.ofEq _ _ hK₁₀s)
  delta HasFourJointGreenKernelData
  refine ⟨ev, hev, Φ, Ψ, hΦ, hΨ, Pn, hPn, hPnEll, evp, hevp, Φp, Ψp, hΦp, hΨp,
    Pp, hPp, hPpEll, κ₀₀, κ₁₀, κ₀₁, κ₁₁, hκ₀₀, hκ₁₀s, hκ₀₁s, hκ₁₁,
    c₀₀, c₁₀, c₀₁, c₁₁, hc₀₀, hc₁₀, hc₀₁, hc₁₁, hb₀₀, ?_, ?_, hb₁₁,
    hr₀₀, hC₁₀s hr₁₀s, hC₀₁s hr₀₁s, hr₁₁, hf₀₀, ?_, ?_, hf₁₁⟩
  · intro u hu
    have hn := hb₁₀s u (hK₁₀s.symm ▸ hu)
    exact hn.trans_eq (congrArg (fun t : ℝ ↦ c₁₀ * t) (hN₁₀s u))
  · intro u hu
    have hn := hb₀₁s u (hK₀₁s.symm ▸ hu)
    exact hn.trans_eq (congrArg (fun t : ℝ ↦ c₀₁ * t) (hN₀₁s u))
  · exact hK₁₀s ▸ hf₁₀s
  · exact hK₀₁s ▸ hf₀₁s


variable {n r a a' : ℕ} {P : Type u} {B : Type v}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

variable
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F.Fiber)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F'.Fiber)
  (hσ : σ.IsSmooth (n := r) (r := F.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) 𝓘(ℝ, OrthogonalGroupModel r))
  (ρ ρp : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "K" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z
local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z
local notation "C" => fun b : B ↦ E b ⊗[ℂ] K b
local notation "C'" => fun b : B ↦ E' b ⊗[ℂ] K b
local notation "Kp" => AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
local notation "Cp" => fun b : B ↦ E b ⊗[ℂ] Kp b
local notation "Cp'" => fun b : B ↦ E' b ⊗[ℂ] Kp b

/-- The four actual Green comparisons for the specified atlas operators and two kernel bases. -/
def HasAssociatedFourJointGreenRealizationInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1) (_hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1) (_hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (_ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa ep e
  letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
  letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  letI : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  letI : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  letI : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  letI : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  letI : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  letI : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  letI : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  letI : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  letI : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AU' := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρ)
  let AK₀ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρp)
  let AK₁ := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
    (associatedOrthogonalRepresentationAtlas S ρp)
  let H := C₀.horizontalLift S E A' σ' E' hA'
  let H₀ := C₀.horizontalLift S E A σ E' hA
  let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Va := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Qa hQa
  let Va' := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA Qa hQa
  let Pc := C₀.coefficientOperator S E E' ρ
  let Pcp := C₀.coefficientOperator S E E' ρp
  let gramMinus (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, k'.pairing y ((e s).val.val y) ((e t).val.val y) ∂ν
  let gramPlus (s t : Fin ρp.dimension → ℂ) :=
    ∫ y, k.pairing y ((ep s).val.val y) ((ep t).val.val y) ∂ν
  exact HasFourJointGreenMetricComparison (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (EvaluationPlus := Hom ((πS : Z → B) *ᵖ Kp) D)
    (C₀ := C) (C₁ := C') (D₀ := Cp) (D₁ := Cp')
    (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' AK₀ AK₁ H H₀ V V' Va Va' Pc Pcp
    (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
    (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E ρp h.pairing gramPlus)
    (IsAssociatedKernelGramPairing S E' ρp h'.pairing gramPlus)
    (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
    (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦
      ∀ u : AC.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
    (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦
      ∀ u : AC'.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)
    (IsAssociatedKernelEvaluation S σ ρp (fun v ↦ (ep v).val.val))
    (fun ev (Φ : AtlasCoefficientKernelEquiv AK₀ AT AT' V) ↦
      ∀ u : AK₀.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ ρp ev u.val (Φ u).val.val)
    (fun ev (Ψ : AtlasCoefficientKernelEquiv AK₁ AU AU' V') ↦
      ∀ u : AK₁.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ ρp ev u.val (Ψ u).val.val)

private theorem HasAssociatedFourJointGreenRealizationInAtlas.of_comparisons
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1) (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1) (hQa : Qa.IsEquivariant IG σ' σ hA' hA)
      (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker)
      (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      HasAssociatedKernelPairGreenRealizationInAtlas S E E' F F' σ σ' ρ
        μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa e →
      HasAssociatedKernelPairGreenRealizationInAtlas S E E' F' F σ' σ ρp
        μ ν hν C₀ h h' k' k A' A hA' hA Qa hQa Q hQ ep →
      HasAssociatedFourJointGreenRealizationInAtlas S E E' F F' σ σ' ρ ρp
        μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa ep e := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa ep e hminus hplus
  delta HasAssociatedFourJointGreenRealizationInAtlas
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') := tensorTopology (E := E') (F := K)
  let : TopologicalSpace (TotalSpace Unit Cp) := tensorTopology (E := E) (F := Kp)
  let : TopologicalSpace (TotalSpace Unit Cp') := tensorTopology (E := E') (F := Kp)
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  intro AT AT' AU AU' AC AC' AK₀ AK₁ H H₀ V V' Va Va' Pc Pcp gramMinus gramPlus
  refine HasFourJointGreenMetricComparison.of_comparisons (n := n) (m := n + r)
    (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (EvaluationPlus := Hom ((πS : Z → B) *ᵖ Kp) D)
    (C₀ := C) (C₁ := C') (D₀ := Cp) (D₁ := Cp')
    (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η AT AU AT' AU' AC AC' AK₀ AK₁ H H₀ V V' Va Va' Pc Pcp
    (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E σ' h.toCore k'.toCore)
    (IsAssociatedSphereTensorPairing S E' σ' h'.toCore k'.toCore)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E ρp h.pairing gramPlus)
    (IsAssociatedKernelGramPairing S E' ρp h'.pairing gramPlus)
    (IsAssociatedKernelEvaluation S σ' ρ (fun v ↦ (e v).val.val))
    (fun ev (Φ : AtlasCoefficientKernelEquiv AC AT' AT Va) ↦
      ∀ u : AC.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
    (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' AU' AU Va') ↦
      ∀ u : AC'.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)
    (IsAssociatedKernelEvaluation S σ ρp (fun v ↦ (ep v).val.val))
    (fun ev (Φ : AtlasCoefficientKernelEquiv AK₀ AT AT' V) ↦
      ∀ u : AK₀.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ ρp ev u.val (Φ u).val.val)
    (fun ev (Ψ : AtlasCoefficientKernelEquiv AK₁ AU AU' V') ↦
      ∀ u : AK₁.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ ρp ev u.val (Ψ u).val.val) ?_ ?_
  · delta HasAssociatedKernelPairGreenRealizationInAtlas at hminus
    dsimp (config := { zetaDelta := true }) only at hminus ⊢
    exact hminus
  · delta HasAssociatedKernelPairGreenRealizationInAtlas at hplus
    dsimp (config := { zetaDelta := true }) only at hplus ⊢
    exact hplus

private theorem associated_reversePair_transport
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q Qaa : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA') (hQaa : Qaa.IsEquivariant IG σ σ' hA hA')
      (Qa : AtlasPseudodifferentialOperator A' A 1) (hQa : Qa.IsEquivariant IG σ' σ hA' hA),
      Qaa = Q →
      (∀ (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Qaa.toLinearMap.ker),
        (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
          (ep (ρp.representation g v)).val.val (g • y) =
            σ.linearMap g y ((ep v).val.val y)) →
        HasAssociatedKernelPairGreenRealizationInAtlas S E E' F' F σ' σ ρp
          μ ν hν C₀ h h' k' k A' A hA' hA Qa hQa Qaa hQaa ep) →
      ∀ (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
        (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
          (ep (ρp.representation g v)).val.val (g • y) =
            σ.linearMap g y ((ep v).val.val y)) →
        HasAssociatedKernelPairGreenRealizationInAtlas S E E' F' F σ' σ ρp
          μ ν hν C₀ h h' k' k A' A hA' hA Qa hQa Q hQ ep := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q Qaa hQ hQaa Qa hQa hEq hplus
  subst Qaa
  exact hplus

/-- The same two actual coefficient PDOs identify all four prescribed closed joint kernels. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_fourJointGreenRealization
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (g : G) (y : Y) (s t : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y s) (σ.linearMap g y t) = k.pairing y s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (g : G) (y : Y) (s t : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y s) (σ'.linearMap g y t) = k'.pairing y s t)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let Q := Qn.toAtlasPseudodifferentialOperator
    let hQ := (Qn.isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr hQng
    let Qa := (Qn.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    let hQa := ((Qn.metricFormalAdjoint k k').isEquivariant_toAtlas_iff
      IG σ' σ hσ' hσ).mpr
        (Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng)
    ∀ (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
      (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
        (ep (ρp.representation g v)).val.val (g • y) =
          σ.linearMap g y ((ep v).val.val y)) →
    ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Qa.toLinearMap.ker),
      (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
        (e (ρ.representation g v)).val.val (g • y) =
          σ'.linearMap g y ((e v).val.val y)) →
      HasAssociatedFourJointGreenRealizationInAtlas S E E' F F' σ σ' ρ ρp
        μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa ep e := by
  classical
  -- Apply the Green construction to both sphere orientations.
  let Qna := Qn.metricFormalAdjoint k k'
  have hQna : Qna.IsElliptic := (Qn.isElliptic_metricFormalAdjoint_iff k k').mpr hQn
  have hQnag : Qna.IsEquivariant IG σ' σ hσ' hσ :=
    Qn.isEquivariant_metricFormalAdjoint IG σ σ' hσ hσ' k k' hk hk' hν hQng
  have hminus := C₀.exists_associated_kernelPairGreenRealization
    S E E' F F' σ σ' hσ hσ' ρ μ ν hν hC h h' k k' hk hk' Qn hQn hQng
      L₀ L₁ Jbase Jbase' b b' hJbase hJbase'
  have hdouble : (Qn.metricFormalAdjoint k k').metricFormalAdjoint k' k = Qn :=
    Qn.metricFormalAdjoint_metricFormalAdjoint k k'
  have hplus := C₀.exists_associated_kernelPairGreenRealization
    S E E' F' F σ' σ hσ' hσ ρp μ ν hν hC h h' k' k hk' hk Qna hQna hQnag
      L₁ L₀ Jbase Jbase' b b' hJbase hJbase'
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Qa hQa ep hep e he
  -- Identify the second metric adjoint with the original sphere operator.
  let Qaa := (Qna.metricFormalAdjoint k' k).toAtlasPseudodifferentialOperator
  have hQaa : Qaa.IsEquivariant IG σ σ' hA hA' :=
    ((Qna.metricFormalAdjoint k' k).isEquivariant_toAtlas_iff IG σ σ' hσ hσ').mpr
      (Qna.isEquivariant_metricFormalAdjoint IG σ' σ hσ' hσ k' k hk' hk hν hQnag)
  have hEq : Qaa = Q :=
    congrArg PseudodifferentialOperator.toAtlasPseudodifferentialOperator hdouble
  have hplus' := associated_reversePair_transport
    S E E' F F' σ σ' ρp μ ν hν C₀ h h' k k'
    A A' hA hA' Q Qaa hQ hQaa Qa hQa hEq hplus
  exact HasAssociatedFourJointGreenRealizationInAtlas.of_comparisons
    S E E' F F' σ σ' ρ ρp μ ν hν C₀ h h' k k' A A' hA hA' Q hQ Qa hQa ep e
    (hminus e he) (hplus' ep hep)

end AtiyahSinger
