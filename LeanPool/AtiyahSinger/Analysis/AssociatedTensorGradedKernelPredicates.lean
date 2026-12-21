/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelCoefficientNativeMetric
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorFourJointGreenConstruction
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedOperator
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorOppositeJointL2Realization
public import LeanPool.AtiyahSinger.Analysis.EquivariantSectionSupport
public import LeanPool.AtiyahSinger.Analysis.GradedJointFormalAdjoint
public import LeanPool.AtiyahSinger.Analysis.GradedJointRange
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasKernelEquivalence
public import LeanPool.AtiyahSinger.Analysis.SmoothEquivariantIndex

/-!
# Graded kernel comparison predicates

These predicates retain the prescribed native metric models, closed joint graphs,
signed graded operators, full sphere kernel representations and coefficient
Green comparisons. The abstract graph and metric arguments are independent of
the concrete associated atlases.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- Forget the prescribed rank while retaining the complete native metric model. -/
def NativeAtlasMetricModel.toGreen
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] {A : SmoothComplexBundleAtlas (n := m) E}
    {l : ContinuousHermitianMetric E} {rank : ℕ} (model : NativeAtlasMetricModel A l rank) :
    NativeGreenMetricModel A l :=
  ⟨model.bundle, model.metric, model.comparison, model.pairing_eq⟩

/-- A comparison of the four joint maps with a further conclusion. -/
def NativeFourJointKernelConclusion {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    {rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ}
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁) : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.bundle.rank)) native₀₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.bundle.rank)) native₁₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.bundle.rank)) native₀₁.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.bundle.rank)) native₁₁.bundle.Fiber
  let X₀ := native₀₀.metric.L2SectionSpace η
  let X₁ := native₁₁.metric.L2SectionSpace η
  let Y₀ := native₁₀.metric.L2SectionSpace η
  let Y₁ := native₀₁.metric.L2SectionSpace η
  (X₀ →ₗ.[ℂ] (Y₀ × Y₁)) → (X₁ →ₗ.[ℂ] (Y₀ × Y₁)) →
  (Y₀ →ₗ.[ℂ] (X₀ × X₁)) → (Y₁ →ₗ.[ℂ] (X₀ × X₁)) →
  Prop → Prop

/-- A property of the six closed maps on the four given native metric completions. -/
def NativeGradedKernelConclusion {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    {rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ}
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁) : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.bundle.rank)) native₀₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.bundle.rank)) native₁₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.bundle.rank)) native₀₁.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.bundle.rank)) native₁₁.bundle.Fiber
  let X₀ := native₀₀.metric.L2SectionSpace η
  let X₁ := native₁₁.metric.L2SectionSpace η
  let Y₀ := native₁₀.metric.L2SectionSpace η
  let Y₁ := native₀₁.metric.L2SectionSpace η
  (X₀ →ₗ.[ℂ] (Y₀ × Y₁)) → (X₁ →ₗ.[ℂ] (Y₀ × Y₁)) →
  (Y₀ →ₗ.[ℂ] (X₀ × X₁)) → (Y₁ →ₗ.[ℂ] (X₀ × X₁)) →
  (WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁)) →
  (WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁)) → Prop

/-- A common conclusion over the four specified native models and their six closed maps. -/
def NativeGradedKernelModelConclusion {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ) : Type _ :=
  ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
    NativeGradedKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁

/-- Extend a four-joint comparison by the range and kernel properties of the graded maps. -/
def NativeGradedKernelModelConclusion.ofFourJointComparison {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ)
    (comparison : ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
      (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
      (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
      (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
      (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
      (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
      NativeFourJointKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁) :
    NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ := by
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  let Even := WithLp 2 (X₀ × X₁)
  let Odd := WithLp 2 (Y₀ × Y₁)
  exact comparison l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁
    (IsClosed (L.toFun.range : Set Odd) ∧ FiniteDimensional ℂ L.ker ∧
      IsClosed (La.toFun.range : Set Even) ∧ FiniteDimensional ℂ La.ker)

/-- Both signed graded graphs and their four joint kernels, with a common conclusion. -/
def HasNativeGradedKernelGraphs {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    {rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ}
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁)
    (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (H₀' : Index → A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁' : Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (finish : NativeGradedKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁) : Prop :=
  let N₀₀ := native₀₀.bundle
  let N₁₀ := native₁₀.bundle
  let N₀₁ := native₀₁.bundle
  let N₁₁ := native₁₁.bundle
  let k₀₀ := native₀₀.metric
  let k₁₀ := native₁₀.metric
  let k₀₁ := native₀₁.metric
  let k₁₁ := native₁₁.metric
  letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  ∃ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
  H₀a = ∑ j, H₀' j ∧ H₁a = ∑ j, H₁' j ∧
  (∀ u v, (∫ z, (l₁₀.toCore z).inner ((H₀ u).val z) (v.val z) ∂η) =
    ∫ z, (l₀₀.toCore z).inner (u.val z) ((H₀a v).val z) ∂η) ∧
  (∀ u v, (∫ z, (l₁₁.toCore z).inner ((H₁ u).val z) (v.val z) ∂η) =
    ∫ z, (l₀₁.toCore z).inner (u.val z) ((H₁a v).val z) ∂η) ∧
  (∀ u v, (∫ z, (l₀₁.toCore z).inner ((V₀ u).val z) (v.val z) ∂η) =
    ∫ z, (l₀₀.toCore z).inner (u.val z) ((V₀a v).val z) ∂η) ∧
  (∀ u v, (∫ z, (l₁₁.toCore z).inner ((V₁ u).val z) (v.val z) ∂η) =
    ∫ z, (l₁₀.toCore z).inner (u.val z) ((V₁a v).val z) ∂η) ∧
  let S₀₀ := SmoothAtlasNativeComparison.sectionEquiv A₀₀ N₀₀ native₀₀.comparison
  let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
  let S₁₀ := SmoothAtlasNativeComparison.sectionEquiv A₁₀ N₁₀ native₁₀.comparison
  let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
  let S₀₁ := SmoothAtlasNativeComparison.sectionEquiv A₀₁ N₀₁ native₀₁.comparison
  let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
  let S₁₁ := SmoothAtlasNativeComparison.sectionEquiv A₁₁ N₁₁ native₁₁.comparison
  let i₁₁ := (k₁₁.smoothToL2 η).comp S₁₁.toLinearMap
  let X₀ := k₀₀.L2SectionSpace η
  let X₁ := k₁₁.L2SectionSpace η
  let Y₀ := k₁₀.L2SectionSpace η
  let Y₁ := k₀₁.L2SectionSpace η
  let Even := WithLp 2 (X₀ × X₁)
  let Odd := WithLp 2 (Y₀ × Y₁)
  let Joint₀ := X₀ →ₗ.[ℂ] (Y₀ × Y₁)
  let Joint₁ := X₁ →ₗ.[ℂ] (Y₀ × Y₁)
  let Graded := Even →ₗ.[ℂ] Odd
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ
    (X₀) (X₁)
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ
    (Y₀) (Y₁)
  let iEven : (A₀₀.smoothSections × A₁₁.smoothSections) →ₗ[ℂ] Even :=
    cEven.symm.toLinearMap.comp (i₀₀.prodMap i₁₁)
  let dSmooth : (A₀₀.smoothSections × A₁₁.smoothSections) →ₗ[ℂ] Odd :=
    cOdd.symm.toLinearMap.comp
    (((i₁₀.comp H₀).coprod (-(i₁₀.comp V₁a))).prod
      ((i₀₁.comp V₀).coprod (i₀₁.comp H₁a)))
  ∃ (R₀ : Joint₀)
    (R₁ : Joint₁),
    R₀.graph = (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.topologicalClosure ∧
    R₀.IsClosed ∧ Dense (R₀.domain : Set (X₀)) ∧
    R₁.graph = (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.topologicalClosure ∧
    R₁.IsClosed ∧ Dense (R₁.domain : Set (X₁)) ∧
    (∀ (u : R₀.domain) (v : R₁.domain),
      inner ℂ (R₀ u).1 (R₁ v).1 = inner ℂ (R₀ u).2 (R₁ v).2) ∧
    ∃ L : Graded,
      L.IsClosed ∧ Dense (L.domain : Set Even) ∧
      L.graph = (iEven.prod dSmooth).range.topologicalClosure ∧
      L.domain = (R₀.domain.prod R₁.domain).comap cEven.toLinearMap ∧
      L.ker = (R₀.ker.prod R₁.ker).comap cEven.toLinearMap ∧
      (∀ (u : R₀.domain) (v : R₁.domain),
        (WithLp.toLp 2 (u.val, v.val),
          WithLp.toLp 2 ((R₀ u).1 - (R₁ v).1, (R₀ u).2 + (R₁ v).2)) ∈ L.graph) ∧
      (∀ (s : A₀₀.smoothSections) (t : A₁₁.smoothSections),
        iEven (s, t) ∈ L.ker ↔
          (H₀ s = 0 ∧ V₀ s = 0) ∧ (V₁a t = 0 ∧ H₁a t = 0)) ∧
      ∃ (R₁₀ : k₁₀.L2SectionSpace η →ₗ.[ℂ]
          (k₀₀.L2SectionSpace η × k₁₁.L2SectionSpace η))
        (R₀₁ : k₀₁.L2SectionSpace η →ₗ.[ℂ]
          (k₀₀.L2SectionSpace η × k₁₁.L2SectionSpace η)),
        R₁₀.graph =
          (i₁₀.prod ((i₀₀.comp H₀a).prod (i₁₁.comp V₁))).range.topologicalClosure ∧
        R₁₀.IsClosed ∧ Dense (R₁₀.domain : Set (k₁₀.L2SectionSpace η)) ∧
        R₀₁.graph =
          (i₀₁.prod ((i₀₀.comp V₀a).prod (i₁₁.comp H₁))).range.topologicalClosure ∧
        R₀₁.IsClosed ∧ Dense (R₀₁.domain : Set (k₀₁.L2SectionSpace η)) ∧
        (∀ (u : R₁₀.domain) (v : R₀₁.domain),
          inner ℂ (R₁₀ u).1 (R₀₁ v).1 = inner ℂ (R₁₀ u).2 (R₀₁ v).2) ∧
        let jOdd := cOdd.symm.toLinearMap.comp (i₁₀.prodMap i₀₁)
        let aSmooth := cEven.symm.toLinearMap.comp
          (((i₀₀.comp H₀a).coprod (i₀₀.comp V₀a)).prod
            ((-(i₁₁.comp V₁)).coprod (i₁₁.comp H₁)))
        ∃ La : Odd →ₗ.[ℂ] Even,
          La.IsClosed ∧ Dense (La.domain : Set Odd) ∧
          La.domain = (R₁₀.domain.prod R₀₁.domain).comap cOdd.toLinearMap ∧
          La.ker = (R₁₀.ker.prod R₀₁.ker).comap cOdd.toLinearMap ∧
          La.graph = (jOdd.prod aSmooth).range.topologicalClosure ∧
          L.IsFormalAdjoint La ∧
          finish R₀ R₁ R₁₀ R₀₁ L La

/-- Four metric models and local adjoints determine the common signed graded realization. -/
def HasNativeGradedKernelComparison {m : ℕ} {M Index : Type*} [Fintype Index]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E₀₀ E₁₀ E₀₁ E₁₁ : M → Type*}
    [∀ z, AddCommGroup (E₀₀ z)] [∀ z, Module ℂ (E₀₀ z)] [TopologicalSpace (TotalSpace Unit E₀₀)]
    [∀ z, AddCommGroup (E₁₀ z)] [∀ z, Module ℂ (E₁₀ z)] [TopologicalSpace (TotalSpace Unit E₁₀)]
    [∀ z, AddCommGroup (E₀₁ z)] [∀ z, Module ℂ (E₀₁ z)] [TopologicalSpace (TotalSpace Unit E₀₁)]
    [∀ z, AddCommGroup (E₁₁ z)] [∀ z, Module ℂ (E₁₁ z)] [TopologicalSpace (TotalSpace Unit E₁₁)]
    (A₀₀ : SmoothComplexBundleAtlas (n := m) E₀₀) (A₁₀ : SmoothComplexBundleAtlas (n := m) E₁₀)
    (A₀₁ : SmoothComplexBundleAtlas (n := m) E₀₁) (A₁₁ : SmoothComplexBundleAtlas (n := m) E₁₁)
    (p₀₀ : ContinuousHermitianMetric E₀₀ → Prop) (p₁₀ : ContinuousHermitianMetric E₁₀ → Prop)
    (p₀₁ : ContinuousHermitianMetric E₀₁ → Prop) (p₁₁ : ContinuousHermitianMetric E₁₁ → Prop)
    (rank₀₀ rank₁₀ rank₀₁ rank₁₁ : ℕ)
    (H₀ : A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (H₁ : A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (localAdjoints₀ : ((Index → A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections) → Prop) → Prop)
    (localAdjoints₁ : ((Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) → Prop) → Prop)
    (finish : NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁) : Prop :=
  ∃ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
    (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
    A₀₀.IsSmoothHermitianMetric l₀₀ ∧ A₁₀.IsSmoothHermitianMetric l₁₀ ∧
    A₀₁.IsSmoothHermitianMetric l₀₁ ∧ A₁₁.IsSmoothHermitianMetric l₁₁ ∧
    p₀₀ l₀₀ ∧ p₁₀ l₁₀ ∧ p₀₁ l₀₁ ∧ p₁₁ l₁₁ ∧
    localAdjoints₀ fun H₀' ↦ localAdjoints₁ fun H₁' ↦
      HasNativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'
        (finish l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁)

/-- Native metric realizations of the two coefficient representations. -/
def HasGradedCoefficientMetricModels {n : ℕ} {Base : Type*} [TopologicalSpace Base]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    {C₀ C₁ D₀ D₁ : Base → Type*}
    [∀ b, AddCommGroup (C₀ b)] [∀ b, Module ℂ (C₀ b)]
    [TopologicalSpace (TotalSpace Unit C₀)]
    [∀ b, AddCommGroup (C₁ b)] [∀ b, Module ℂ (C₁ b)]
    [TopologicalSpace (TotalSpace Unit C₁)]
    [∀ b, AddCommGroup (D₀ b)] [∀ b, Module ℂ (D₀ b)]
    [TopologicalSpace (TotalSpace Unit D₀)]
    [∀ b, AddCommGroup (D₁ b)] [∀ b, Module ℂ (D₁ b)]
    [TopologicalSpace (TotalSpace Unit D₁)]
    (AC : SmoothComplexBundleAtlas (n := n) C₀) (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (AK₀ : SmoothComplexBundleAtlas (n := n) D₀) (AK₁ : SmoothComplexBundleAtlas (n := n) D₁)
    (rankC₀ rankC₁ rankD₀ rankD₁ : ℕ)
    (gramC₀ : ContinuousHermitianMetric C₀ → Prop) (gramC₁ : ContinuousHermitianMetric C₁ → Prop)
    (gramD₀ : ContinuousHermitianMetric D₀ → Prop) (gramD₁ : ContinuousHermitianMetric D₁ → Prop)
    (finish : ∀ (d₀ : ContinuousHermitianMetric D₀) (d₁ : ContinuousHermitianMetric D₁)
      (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁),
      NativeAtlasMetricModel AK₀ d₀ rankD₀ → NativeAtlasMetricModel AK₁ d₁ rankD₁ →
      NativeAtlasMetricModel AC c₀ rankC₀ → NativeAtlasMetricModel AC' c₁ rankC₁ → Prop) : Prop :=
  ∃ (d₀ : ContinuousHermitianMetric D₀) (d₁ : ContinuousHermitianMetric D₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (nativeD₀ : NativeAtlasMetricModel AK₀ d₀ rankD₀)
    (nativeD₁ : NativeAtlasMetricModel AK₁ d₁ rankD₁)
    (nativeC₀ : NativeAtlasMetricModel AC c₀ rankC₀)
    (nativeC₁ : NativeAtlasMetricModel AC' c₁ rankC₁),
    AK₀.IsSmoothHermitianMetric d₀ ∧ AK₁.IsSmoothHermitianMetric d₁ ∧
    AC.IsSmoothHermitianMetric c₀ ∧ AC'.IsSmoothHermitianMetric c₁ ∧
    gramC₀ c₀ ∧ gramC₁ c₁ ∧ gramD₀ d₀ ∧ gramD₁ d₁ ∧
    finish d₀ d₁ c₀ c₁ nativeD₀ nativeD₁ nativeC₀ nativeC₁

/-- Coefficient models and all four Green comparisons in the specified joint graphs. -/
def HasNativeGradedCoefficientGreenRealization {n m : ℕ}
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
    (rankC₀ rankC₁ rankD₀ rankD₁ : ℕ)
    (gramC₀ : ContinuousHermitianMetric C₀ → Prop) (gramC₁ : ContinuousHermitianMetric C₁ → Prop)
    (gramD₀ : ContinuousHermitianMetric D₀ → Prop) (gramD₁ : ContinuousHermitianMetric D₁ → Prop)
    (l₀ : ContinuousHermitianMetric F₀) (l₁ : ContinuousHermitianMetric F₁)
    (l₂ : ContinuousHermitianMetric F₂) (l₃ : ContinuousHermitianMetric F₃)
    {rank₀ rank₁ rank₂ rank₃ : ℕ}
    (model₀ : NativeAtlasMetricModel AT l₀ rank₀) (model₁ : NativeAtlasMetricModel AU l₁ rank₁)
    (model₂ : NativeAtlasMetricModel AT' l₂ rank₂) (model₃ : NativeAtlasMetricModel AU' l₃ rank₃) :
    let k₀ := model₀.metric
    let k₁ := model₁.metric
    let k₂ := model₂.metric
    let k₃ := model₃.metric
    ∀ (_R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (_R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η))
      (_R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η))
      (_R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)),
      Prop → Prop := by
  intro k₀ k₁ k₂ k₃ R₀₀ R₁₁ R₁₀ R₀₁ conclusion
  exact HasGradedCoefficientMetricModels AC AC' AK₀ AK₁
    rankC₀ rankC₁ rankD₀ rankD₁ gramC₀ gramC₁ gramD₀ gramD₁
    (fun d₀ d₁ c₀ c₁ nativeD₀ nativeD₁ nativeC₀ nativeC₁ ↦
      HasFourJointGreenKernelData μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁ nativeD₀.toGreen nativeD₁.toGreen
        nativeC₀.toGreen nativeC₁.toGreen
        model₀.toGreen model₁.toGreen model₂.toGreen model₃.toGreen
        R₀₀ R₁₁ R₁₀ R₀₁ ∧ conclusion)

variable {n r a : ℕ} {P : Type u} {B : Type v} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type w) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (F F' : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))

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
  (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
  (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
  (hk : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F.Fiber y),
      k.pairing (g • y) (σ.linearMap g y u) (σ.linearMap g y v) = k.pairing y u v)
  (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (g : Matrix.orthogonalGroup (Fin r) ℝ) (y : OrthogonalSphere r) (u v : F'.Fiber y),
      k'.pairing (g • y) (σ'.linearMap g y u) (σ'.linearMap g y v) = k'.pairing y u v)
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

variable {a' : ℕ} [T2Space B] [SecondCountableTopology B]
  (E' : B → Type w') [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

/-- The parameter space for the four joint maps and a further conclusion. -/
def AssociatedFourJointKernelComparisonType : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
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
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  ∀ (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η]
    (A₀₀ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T)
    (A₁₀ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U)
    (A₀₁ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T')
    (A₁₁ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U')
    (_V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (_V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (_V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (_V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections)
    (l₀₀ : ContinuousHermitianMetric T) (l₁₀ : ContinuousHermitianMetric U)
    (l₀₁ : ContinuousHermitianMetric T') (l₁₁ : ContinuousHermitianMetric U')
    (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ (a * F.rank))
    (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ (a' * F.rank))
    (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ (a * F'.rank))
    (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ (a' * F'.rank)),
    NativeFourJointKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁

/-- The parameter space for the four coefficient comparisons in a prescribed atlas square. -/
def AssociatedGradedKernelCoefficientRealizationsType : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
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
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  letI := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  ∀ (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η]
    (A₀₀ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T)
    (A₁₀ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U)
    (A₀₁ : SmoothComplexBundleAtlas.{max v w, u, max u w} (n := n + r) T')
    (A₁₁ : SmoothComplexBundleAtlas.{max v w', u, max u w'} (n := n + r) U')
    (_V₀ : A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections)
    (_V₁ : A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections)
    (_V₀a : A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (_V₁a : A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections),
    NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)


/-- Sphere operators and their prescribed associated atlas square. -/
def AssociatedGradedKernelCoefficientDataType : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
    (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
    (_QA : AtlasPseudodifferentialOperator A A' 1) (_JA : AtlasPseudodifferentialOperator A' A 1),
    AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a') S E F F' σ σ' E'

/-- The coefficient comparisons use the specified atlas maps and fiber evaluations. -/
def HasAssociatedGradedKernelCoefficientComparison
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y)
    (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) :
    AssociatedFourJointKernelComparisonType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedFourJointKernelComparisonType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  let K := AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation
  let Kp := AssociatedVectorFiber S.toIsPrincipalBundle ρp.representation
  let C := fun x : B ↦ E x ⊗[ℂ] K x
  let C' := fun x : B ↦ E' x ⊗[ℂ] K x
  let Cp := fun x : B ↦ E x ⊗[ℂ] Kp x
  let Cp' := fun x : B ↦ E' x ⊗[ℂ] Kp x
  let : TopologicalSpace (TotalSpace Unit C) := tensorTopology (E := E) (F := K)
  let : TopologicalSpace (TotalSpace Unit C') :=
    tensorTopology (E := E') (F := K)
  let : TopologicalSpace (TotalSpace Unit Cp) :=
    tensorTopology (E := E) (F := Kp)
  let : TopologicalSpace (TotalSpace Unit Cp') :=
    tensorTopology (E := E') (F := Kp)
  let AC := tensorSmoothAtlas
    (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
  let AC' := tensorSmoothAtlas
    (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
      (associatedOrthogonalRepresentationAtlas S ρ)
  let AK₀ := tensorSmoothAtlas
    (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρp)
  let AK₁ := tensorSmoothAtlas
    (nativeSmoothComplexBundleAtlas (n := n) (r := a') E')
      (associatedOrthogonalRepresentationAtlas S ρp)
  let Pc := C₀.coefficientOperator S E E' ρ
  let Pcp := C₀.coefficientOperator S E E' ρp
  let gramMinus (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, k'.pairing y (evaluateMinus s y) (evaluateMinus t y) ∂ν
  let gramPlus (s t : Fin ρp.dimension → ℂ) :=
    ∫ y, k.pairing y (evaluatePlus s y) (evaluatePlus t y) ∂ν
  exact HasNativeGradedCoefficientGreenRealization (n := n) (m := n + r) (Base := B) (Total := Z)
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D')
    (EvaluationPlus := Hom ((πS : Z → B) *ᵖ Kp) D)
    (C₀ := C) (C₁ := C') (D₀ := Cp) (D₁ := Cp')
    (F₀ := T) (F₁ := U) (F₂ := T') (F₃ := U')
    μ η A₀₀ A₁₀ A₀₁ A₁₁ AC AC' AK₀ AK₁ V₀ V₁ V₀a V₁a Pc Pcp
    (IsAssociatedKernelEvaluation S σ' ρ evaluateMinus)
    (fun ev (Φ : AtlasCoefficientKernelEquiv AC A₀₁ A₀₀ V₀a) ↦
      ∀ u : AC.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ' ρ ev u.val (Φ u).val.val)
    (fun ev (Ψ : AtlasCoefficientKernelEquiv AC' A₁₁ A₁₀ V₁a) ↦
      ∀ u : AC'.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ' ρ ev u.val (Ψ u).val.val)
    (IsAssociatedKernelEvaluation S σ ρp evaluatePlus)
    (fun ev (Φp : AtlasCoefficientKernelEquiv AK₀ A₀₀ A₀₁ V₀) ↦
      ∀ u : AK₀.smoothSections,
        IsAssociatedTensorEvaluationSection S E σ ρp ev u.val (Φp u).val.val)
    (fun ev (Ψp : AtlasCoefficientKernelEquiv AK₁ A₁₀ A₁₁ V₁) ↦
      ∀ u : AK₁.smoothSections,
        IsAssociatedTensorEvaluationSection S E' σ ρp ev u.val (Ψp u).val.val)
    (a * ρ.dimension) (a' * ρ.dimension) (a * ρp.dimension) (a' * ρp.dimension)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gramMinus)
    (IsAssociatedKernelGramPairing S E ρp h.pairing gramPlus)
    (IsAssociatedKernelGramPairing S E' ρp h'.pairing gramPlus)
    (rank₀ := a * F.rank) (rank₁ := a' * F.rank)
    (rank₂ := a * F'.rank) (rank₃ := a' * F'.rank)

/-- The coefficient models use the two specified fiber evaluations and joint graphs. -/
def HasAssociatedGradedKernelCoefficientRealizations
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y)
    (ρ ρp : FiniteContinuousRepresentation G)
    (evaluateMinus : (Fin ρ.dimension → ℂ) → ∀ y, F'.Fiber y)
    (evaluatePlus : (Fin ρp.dimension → ℂ) → ∀ y, F.Fiber y) :
    AssociatedGradedKernelCoefficientRealizationsType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientRealizationsType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  exact NativeGradedKernelModelConclusion.ofFourJointComparison η A₀₀ A₁₀ A₀₁ A₁₁
    (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)
    (HasAssociatedGradedKernelCoefficientComparison (S := S) (E := E) (F := F) (F' := F')
      (σ := σ) (σ' := σ') (k := k) (k' := k') (E' := E') C₀ h h' ν ρ ρp
      evaluateMinus evaluatePlus η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a)

/-- Full sphere-kernel representations and coefficient models in the specified joint graphs. -/
def HasAssociatedGradedKernelCoefficientData
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG) :
    AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E' := by
  delta AssociatedGradedKernelCoefficientDataType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' QA JA
  delta AssociatedGradedKernelCoefficientRealizationsType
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η _ A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a
  delta NativeGradedKernelModelConclusion
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
  delta NativeGradedKernelConclusion
  intro X₀ X₁ Y₀ Y₁ R₀ R₁ R₁₀ R₀₁ L La
  exact
    ∃ ρ ρp : FiniteContinuousRepresentation G,
      ∃ (en : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ]
          (Q.metricFormalAdjoint k k').toLinearMap.ker)
        (enp : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
        (∀ (g : G) (v : Fin ρ.dimension → ℂ),
          (en (ρ.representation g v)).val =
            σ'.smoothSectionRepresentation IG hSphere' g (en v).val) ∧
        (∀ (g : G) (v : Fin ρp.dimension → ℂ),
          (enp (ρp.representation g v)).val =
            σ.smoothSectionRepresentation IG hSphere g (enp v).val) ∧
        ∃ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] JA.toLinearMap.ker)
          (ep : (Fin ρp.dimension → ℂ) ≃ₗ[ℂ] QA.toLinearMap.ker),
          (∀ v y, (e v).val.val y = (en v).val.val y) ∧
          (∀ v y, (ep v).val.val y = (enp v).val.val y) ∧
          (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
            (e (ρ.representation g v)).val.val (g • y) =
              σ'.linearMap g y ((e v).val.val y)) ∧
          (∀ (g : G) (y : Y) (v : Fin ρp.dimension → ℂ),
            (ep (ρp.representation g v)).val.val (g • y) =
              σ.linearMap g y ((ep v).val.val y)) ∧
          HasAssociatedGradedKernelCoefficientRealizations (S := S) (E := E) (F := F) (F' := F')
            (σ := σ) (σ' := σ') (k := k) (k' := k') (E' := E') C₀ h h' ν ρ ρp
            (fun v ↦ (e v).val.val) (fun v ↦ (ep v).val.val)
            η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a l₀₀ l₁₀ l₀₁ l₁₁
            native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La

/-- The two prescribed equivariant operators on the original sphere atlas. -/
def AssociatedGradedKernelGreenRealizationInAtlasType : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
    (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
    (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
    (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1),
    QA.IsEquivariant IG σ σ' hA hA' → JA.IsEquivariant IG σ' σ hA' hA → Prop

/-- The type of the native model comparison on the given associated atlas square. -/
def AssociatedGradedKernelAtlasComparisonType
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (_QA : AtlasPseudodifferentialOperator A A' 1) (_JA : AtlasPseudodifferentialOperator A' A 1)
      (_hQA : _QA.IsEquivariant IG σ σ' hA hA') (_hJA : _JA.IsEquivariant IG σ' σ hA' hA),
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
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
    letI : IsSmoothPositiveMeasure (n := n + r) η :=
      isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
    let A₀₀ := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
    NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank) → Prop

/-- The common native metric comparison for the prescribed associated atlas square. -/
def associatedGradedKernelAtlasComparison
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    AssociatedGradedKernelAtlasComparisonType (a := a) (a' := a') (μ := μ)
      S E F F' σ σ' E' ν hν := by
  delta AssociatedGradedKernelAtlasComparisonType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η A₀₀ A₁₀ A₀₁ A₁₁
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let H₀ := C₀.horizontalLift S E A σ E' hA
  let H₁ := C₀.horizontalLift S E A' σ' E' hA'
  let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
  let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' QA hQA
  let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA JA hJA
  let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA JA hJA
  let Kbase (j : Fin C₀.size) := (C₀.piece j).chart.symm ''
    (tsupport (C₀.piece j).input.cutoff ∪ tsupport (C₀.piece j).output.cutoff)
  let localAdjoints {Adjoints : Type _} := HasLocalAdjointWitness (Adjoints := Adjoints)
    (fun β : Fin C₀.size → B → ℝ ↦ ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (β j))
    (fun β ↦ ∀ j, tsupport (β j) ⊆ (S.trivialization (C₀.center j)).baseSet)
    (fun β ↦ ∀ j, ∀ x ∈ Kbase j, β j x = 1)
  let localAdjoints₀ := localAdjoints
    (HasHorizontalAdjointCoordinates (a := a) (a' := a') S E A σ E' C₀ h h' hA)
  let localAdjoints₁ := localAdjoints
    (HasHorizontalAdjointCoordinates (a := a) (a' := a') S E A' σ' E' C₀ h h' hA')
  exact HasNativeGradedKernelComparison (m := n + r) (M := Z) (Index := Fin C₀.size)
    η (E₀₀ := T) (E₁₀ := U) (E₀₁ := T') (E₁₁ := U') A₀₀ A₁₀ A₀₁ A₁₁
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F)
      (σ := σ) (k := k) h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F)
      (σ := σ) (k := k) h')
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F')
      (σ := σ') (k := k') h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F')
      (σ := σ') (k := k') h')
    (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)
    H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁


/-- The coefficient data specialized to the prescribed associated atlas and vertical maps. -/
def associatedGradedKernelAtlasCallback
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (finish : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E') :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  fun (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA) ↦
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
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
    letI : IsSmoothPositiveMeasure (n := n + r) η :=
      isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
    let A₀₀ := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    let A₁₀ := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
    let A₀₁ := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
    let A₁₁ := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
    let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
    let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' QA hQA
    let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA JA hJA
    let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA JA hJA
    finish A A' QA JA η A₀₀ A₁₀ A₀₁ A₁₁ V₀ V₁ V₀a V₁a

/-- The associated atlas square realizes the four joint graphs with the given coefficient data. -/
def HasAssociatedGradedKernelGraphRealizationInAtlas
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (finish : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a') S E F F' σ σ' E') :
    AssociatedGradedKernelGreenRealizationInAtlasType F F' σ σ' := by
  delta AssociatedGradedKernelGreenRealizationInAtlasType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
  exact associatedGradedKernelAtlasComparison S E F F' σ σ' k k' E' C₀ h h' ν hν
    A A' hA hA' QA JA hQA hJA
    (associatedGradedKernelAtlasCallback (μ := μ) S E F F' σ σ' E' ν hν finish
      A A' hA hA' QA JA hQA hJA)


/-- The full graded Green realization in the original associated atlas square. -/
def HasAssociatedGradedKernelGreenRealizationInAtlas
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hSphere : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hSphere' : σ'.IsSmooth (n := r) (r := F'.rank) IG) :
    AssociatedGradedKernelGreenRealizationInAtlasType F F' σ σ' :=
  HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
    (HasAssociatedGradedKernelCoefficientData S E F F' σ σ' k k' E' C₀ h h' ν Q hSphere hSphere')

end AtiyahSinger
