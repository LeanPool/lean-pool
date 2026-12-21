/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenIndexSummary

/-!
# The graded Green core and its coefficient index

Public module ID: M0115.

The original four native bundles, metrics and eight corner maps are retained.
The four auxiliary joint graphs are consumed inside this module: their closed
crossing identities give the two smooth-core crossing identities needed for
compact approximation. Only the signed graded pair, its graph and finite-kernel
properties, and its associated coefficient index cross the module boundary.

This is a same-witness consequence of the original Green construction, without
any assumption of the associated-sphere twisted-product index formula.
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
  t2Space_cotangent locallyCompactSpace_cotangent

/-- The closed signed pair and smooth crossing identities with a prescribed consequence. -/
def HasNativeGradedGreenGraphs {S₀₀ S₁₀ S₀₁ S₁₁ X₀ X₁ Y₀ Y₁ : Type*}
    [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
    [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁]
    (i₀₀ : S₀₀ →ₗ[ℂ] X₀) (i₁₀ : S₁₀ →ₗ[ℂ] Y₀)
    (i₀₁ : S₀₁ →ₗ[ℂ] Y₁) (i₁₁ : S₁₁ →ₗ[ℂ] X₁)
    (H₀ : S₀₀ →ₗ[ℂ] S₁₀) (H₁ : S₀₁ →ₗ[ℂ] S₁₁)
    (V₀ : S₀₀ →ₗ[ℂ] S₀₁) (V₁ : S₁₀ →ₗ[ℂ] S₁₁)
    (H₀a : S₁₀ →ₗ[ℂ] S₀₀) (H₁a : S₁₁ →ₗ[ℂ] S₀₁)
    (V₀a : S₀₁ →ₗ[ℂ] S₀₀) (V₁a : S₁₁ →ₗ[ℂ] S₁₀)
    (graded : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁))
    (gradedAdjoint : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁))
    (finish : Prop) : Prop :=
  let Even := WithLp 2 (X₀ × X₁)
  let Odd := WithLp 2 (Y₀ × Y₁)
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ
    (X₀) (X₁)
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ
    (Y₀) (Y₁)
  let iEven : (S₀₀ × S₁₁) →ₗ[ℂ] Even :=
    cEven.symm.toLinearMap.comp (i₀₀.prodMap i₁₁)
  let dSmooth : (S₀₀ × S₁₁) →ₗ[ℂ] Odd :=
    cOdd.symm.toLinearMap.comp
    (((i₁₀.comp H₀).coprod (-(i₁₀.comp V₁a))).prod
      ((i₀₁.comp V₀).coprod (i₀₁.comp H₁a)))
  let jOdd := cOdd.symm.toLinearMap.comp (i₁₀.prodMap i₀₁)
  let aSmooth := cEven.symm.toLinearMap.comp
    (((i₀₀.comp H₀a).coprod (i₀₀.comp V₀a)).prod
      ((-(i₁₁.comp V₁)).coprod (i₁₁.comp H₁)))
  graded.IsClosed ∧ gradedAdjoint.IsClosed ∧
  graded.graph = (iEven.prod dSmooth).range.topologicalClosure ∧
  gradedAdjoint.graph = (jOdd.prod aSmooth).range.topologicalClosure ∧
  graded.IsFormalAdjoint gradedAdjoint ∧
  (∀ (s : S₀₀) (t : S₁₁),
    inner ℂ ((i₁₀.comp H₀) s) ((i₁₀.comp V₁a) t) =
      inner ℂ ((i₀₁.comp V₀) s) ((i₀₁.comp H₁a) t)) ∧
  (∀ (s : S₁₀) (t : S₀₁),
    inner ℂ ((i₀₀.comp H₀a) s) ((i₀₀.comp V₀a) t) =
      inner ℂ ((i₁₁.comp V₁) s) ((i₁₁.comp H₁) t)) ∧
  finish

/-- Transfer the final consequence without re-elaborating the original graded graph maps. -/
theorem HasNativeGradedGreenGraphs.mono {S₀₀ S₁₀ S₀₁ S₁₁ X₀ X₁ Y₀ Y₁ : Type*}
    [AddCommGroup S₀₀] [Module ℂ S₀₀] [AddCommGroup S₁₀] [Module ℂ S₁₀]
    [AddCommGroup S₀₁] [Module ℂ S₀₁] [AddCommGroup S₁₁] [Module ℂ S₁₁]
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁]
    {i₀₀ : S₀₀ →ₗ[ℂ] X₀} {i₁₀ : S₁₀ →ₗ[ℂ] Y₀}
    {i₀₁ : S₀₁ →ₗ[ℂ] Y₁} {i₁₁ : S₁₁ →ₗ[ℂ] X₁}
    {H₀ : S₀₀ →ₗ[ℂ] S₁₀} {H₁ : S₀₁ →ₗ[ℂ] S₁₁}
    {V₀ : S₀₀ →ₗ[ℂ] S₀₁} {V₁ : S₁₀ →ₗ[ℂ] S₁₁}
    {H₀a : S₁₀ →ₗ[ℂ] S₀₀} {H₁a : S₁₁ →ₗ[ℂ] S₀₁}
    {V₀a : S₀₁ →ₗ[ℂ] S₀₀} {V₁a : S₁₁ →ₗ[ℂ] S₁₀}
    {graded : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁)}
    {gradedAdjoint : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁)}
    {before after : Prop}
    (h : HasNativeGradedGreenGraphs i₀₀ i₁₀ i₀₁ i₁₁ H₀ H₁ V₀ V₁ H₀a H₁a V₀a V₁a
      graded gradedAdjoint before) (transfer : before → after) :
    HasNativeGradedGreenGraphs i₀₀ i₁₀ i₀₁ i₁₁ H₀ H₁ V₀ V₁ H₀a H₁a V₀a V₁a
      graded gradedAdjoint after := by
  obtain ⟨hClosed, hAdjClosed, hGraph, hAdjGraph, hFormal, hCross, hOddCross, hFinish⟩ := h
  exact ⟨hClosed, hAdjClosed, hGraph, hAdjGraph, hFormal, hCross, hOddCross, transfer hFinish⟩

/-- The signed graded and joint-graph certificate on the prescribed two full horizontal adjoints. -/
def HasNativeGradedKernelCoreGraphCertificate {m : ℕ} {M Index : Type*} [Fintype Index]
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
        native₀₀ native₁₀ native₀₁ native₁₁)
    (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) : Prop :=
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
  ∃ (L : Graded) (La : Odd →ₗ.[ℂ] Even),
    HasNativeGradedGreenGraphs i₀₀ i₁₀ i₀₁ i₁₁ H₀ H₁ V₀ V₁ H₀a H₁a V₀a V₁a L La
      (∃ (R₀ : Joint₀) (R₁ : Joint₁)
        (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁)),
        finish R₀ R₁ R₁₀ R₀₁ L La)


/-- Both signed graded graphs and their four joint kernels, with a common conclusion. -/
def HasNativeGradedKernelCoreGraphs {m : ℕ} {M Index : Type*} [Fintype Index]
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
  ∃ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
    HasNativeGradedKernelCoreGraphCertificate η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' finish H₀a H₁a


/-- Restrict the closed joint-graph crossing identities to their smooth cores. -/
theorem HasNativeGradedKernelGraphs.toCore {m : ℕ} {M Index : Type*} [Fintype Index]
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
        native₀₀ native₁₀ native₀₁ native₁₁)
    (hactual : HasNativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' finish) :
    HasNativeGradedKernelCoreGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' finish := by
  delta HasNativeGradedKernelGraphs at hactual
  delta HasNativeGradedKernelCoreGraphs
  obtain ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, hactual⟩ := hactual
  refine ⟨H₀a, H₁a, ?_⟩
  delta HasNativeGradedKernelCoreGraphCertificate
  refine ⟨hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, ?_⟩
  intro S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁ Even Odd Joint₀ Joint₁ Graded
  -- Keep L and La from the same joint-graph certificate while consuming its auxiliary graphs.
  obtain ⟨R₀, R₁, hgraph₀, _hclosed₀, _hdense₀, hgraph₁, _hclosed₁, _hdense₁,
    hcross, L, hLclosed, _hLdense, hLgraph, _hLdom, _hLker, _hL, _hsmoothKer,
    hactual⟩ := hactual
  obtain ⟨R₁₀, R₀₁, hR₁₀, _hc₁₀, _hd₁₀, hR₀₁, _hc₀₁, _hd₀₁,
    hcrossOdd, hactual⟩ := hactual
  obtain ⟨La, hLaclosed, _hLadense, _hLadom, _hLaker, hLagraph, hformal,
    hactual⟩ := hactual
  -- Smooth graph points lie in the specified joint graphs, so closed crossing restricts to them.
  have hcrossSmooth (s : A₀₀.smoothSections) (t : A₁₁.smoothSections) :
      inner ℂ ((i₁₀.comp H₀) s) ((i₁₀.comp V₁a) t) =
        inner ℂ ((i₀₁.comp V₀) s) ((i₀₁.comp H₁a) t) := by
    have hs : (i₀₀ s, ((i₁₀.comp H₀) s, (i₀₁.comp V₀) s)) ∈ R₀.graph := by
      rw [hgraph₀]
      exact (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.le_topologicalClosure ⟨s, rfl⟩
    have ht : (i₁₁ t, ((i₁₀.comp V₁a) t, (i₀₁.comp H₁a) t)) ∈ R₁.graph := by
      rw [hgraph₁]
      exact (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.le_topologicalClosure ⟨t, rfl⟩
    obtain ⟨u, _hu, hRu⟩ := R₀.mem_graph_iff.mp hs
    obtain ⟨v, _hv, hRv⟩ := R₁.mem_graph_iff.mp ht
    simpa only [hRu, hRv] using hcross u v
  -- The opposite signed pair uses its original two joint graphs and the same native cores.
  have hcrossOddSmooth (s : A₁₀.smoothSections) (t : A₀₁.smoothSections) :
      inner ℂ ((i₀₀.comp H₀a) s) ((i₀₀.comp V₀a) t) =
        inner ℂ ((i₁₁.comp V₁) s) ((i₁₁.comp H₁) t) := by
    have hs : (i₁₀ s, ((i₀₀.comp H₀a) s, (i₁₁.comp V₁) s)) ∈ R₁₀.graph := by
      rw [hR₁₀]
      exact (i₁₀.prod ((i₀₀.comp H₀a).prod (i₁₁.comp V₁))).range.le_topologicalClosure ⟨s, rfl⟩
    have ht : (i₀₁ t, ((i₀₀.comp V₀a) t, (i₁₁.comp H₁) t)) ∈ R₀₁.graph := by
      rw [hR₀₁]
      exact (i₀₁.prod ((i₀₀.comp V₀a).prod (i₁₁.comp H₁))).range.le_topologicalClosure ⟨t, rfl⟩
    obtain ⟨u, _hu, hRu⟩ := R₁₀.mem_graph_iff.mp hs
    obtain ⟨v, _hv, hRv⟩ := R₀₁.mem_graph_iff.mp ht
    simpa only [hRu, hRv] using hcrossOdd u v
  exact ⟨L, La, hLclosed, hLaclosed, hLgraph, hLagraph, hformal,
    hcrossSmooth, hcrossOddSmooth, R₀, R₁, R₁₀, R₀₁, hactual⟩


/-- Four native metric models and the local adjoints provide the projected core. -/
def HasNativeGradedKernelCoreComparison {m : ℕ} {M Index : Type*} [Fintype Index]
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
      HasNativeGradedKernelCoreGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'
        (finish l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁)

/-- Preserve all metric and cutoff witnesses while restricting crossing to smooth sections. -/
theorem HasNativeGradedKernelComparison.toCore {m : ℕ} {M Index : Type*} [Fintype Index]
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
      rank₀₀ rank₁₀ rank₀₁ rank₁₁)
    (transfer₀ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₀ before → localAdjoints₀ after)
    (transfer₁ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₁ before → localAdjoints₁ after)
    (h : HasNativeGradedKernelComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ finish) :
    HasNativeGradedKernelCoreComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ finish := by
  obtain ⟨l₀₀, l₁₀, l₀₁, l₁₁, native₀₀, native₁₀, native₀₁, native₁₁,
    hl₀₀, hl₁₀, hl₀₁, hl₁₁, hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, h⟩ := h
  refine ⟨l₀₀, l₁₀, l₀₁, l₁₁, native₀₀, native₁₀, native₀₁, native₁₁,
    hl₀₀, hl₁₀, hl₀₁, hl₁₁, hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, ?_⟩
  apply transfer₀ _ h
  intro H₀' h₁
  apply transfer₁ _ h₁
  intro H₁' h₂
  exact HasNativeGradedKernelGraphs.toCore η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'
    (finish l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁) h₂


/-- The native comparison after fixing its atlas bundles, metrics and ranks. -/
def NativeGradedKernelCoreComparisonPrefixType {m : ℕ} {M Index : Type*}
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
  (A₀₀.smoothSections →ₗ[ℂ] A₁₀.smoothSections) →
    (A₀₁.smoothSections →ₗ[ℂ] A₁₁.smoothSections) →
    (A₀₀.smoothSections →ₗ[ℂ] A₀₁.smoothSections) →
    (A₁₀.smoothSections →ₗ[ℂ] A₁₁.smoothSections) →
    (A₀₁.smoothSections →ₗ[ℂ] A₀₀.smoothSections) →
    (A₁₁.smoothSections →ₗ[ℂ] A₁₀.smoothSections) →
    (((Index → A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections) → Prop) → Prop) →
    (((Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) → Prop) → Prop) →
    NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ → Prop


/-- The native comparison after fixing the four atlas models and six corner maps. -/
def NativeGradedKernelCoreOperatorPrefixType {m : ℕ} {M Index : Type*}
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
  (((Index → A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections) → Prop) → Prop) →
    (((Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) → Prop) → Prop) →
    NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ → Prop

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

/-- The associated atlas comparison type before fixing the corner maps. -/
def AssociatedGradedKernelCoreComparisonPrefixType
    (size : ℕ) (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) : Type _ :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A'),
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
    NativeGradedKernelCoreComparisonPrefixType (Index := Fin size) η A₀₀ A₁₀ A₀₁ A₁₁
      (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)

/-- Specialize the comparison to the four prescribed atlases and metric pairings. -/
def associatedGradedKernelCoreAtlasComparisonPrefix
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    AssociatedGradedKernelCoreComparisonPrefixType (a := a) (a' := a') (μ := μ)
      S E F F' σ σ' E' C₀.size ν hν := by
  delta AssociatedGradedKernelCoreComparisonPrefixType
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA'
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
  let core := HasNativeGradedKernelCoreComparison (m := n + r) (M := Z) (Index := Fin C₀.size)
    η (E₀₀ := T) (E₁₀ := U) (E₀₁ := T') (E₁₁ := U') A₀₀ A₁₀ A₀₁ A₁₁
  exact core
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F)
      (σ := σ) (k := k) h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F)
      (σ := σ) (k := k) h')
    (HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F')
      (σ := σ') (k := k') h)
    (HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F')
      (σ := σ') (k := k') h')
    (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)

/-- The associated atlas comparison after the prescribed corner maps. -/
def AssociatedGradedKernelCoreOperatorPrefixType
    (size : ℕ) (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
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
    NativeGradedKernelCoreOperatorPrefixType (Index := Fin size) η A₀₀ A₁₀ A₀₁ A₁₁
      (a * F.rank) (a' * F.rank) (a * F'.rank) (a' * F'.rank)

/-- Specialize the comparison to the six prescribed corner maps. -/
def associatedGradedKernelCoreAtlasOperatorPrefix
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    AssociatedGradedKernelCoreOperatorPrefixType (a := a) (a' := a') (μ := μ)
      S E F F' σ σ' E' C₀.size ν hν := by
  delta AssociatedGradedKernelCoreOperatorPrefixType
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
  let core := associatedGradedKernelCoreAtlasComparisonPrefix S E F F' σ σ' k k' E'
    C₀ h h' ν hν A A' hA hA'
  exact core H₀ H₁ V₀ V₁ V₀a V₁a

/-- The projected core for the given associated atlas square. -/
def associatedGradedKernelCoreAtlasComparison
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
  intro η A₀₀ A₁₀ A₀₁ A₁₁ finish
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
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
  let core := associatedGradedKernelCoreAtlasOperatorPrefix S E F F' σ σ' k k' E'
    C₀ h h' ν hν A A' hA hA' QA JA hQA hJA
  exact core localAdjoints₀ localAdjoints₁ finish

/-- The original associated atlas square realizes the graded core with its coefficient data. -/
def HasAssociatedGradedKernelCoreRealizationInAtlas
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
  exact associatedGradedKernelCoreAtlasComparison S E F F' σ σ' k k' E' C₀ h h' ν hν
    A A' hA hA' QA JA hQA hJA
    (associatedGradedKernelAtlasCallback (μ := μ) S E F F' σ σ' E' ν hν finish
      A A' hA hA' QA JA hQA hJA)

private theorem associatedGradedKernelCore_of_graph
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (finish : AssociatedGradedKernelCoefficientDataType (a := a) (a' := a')
      S E F F' σ σ' E') :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (QA : AtlasPseudodifferentialOperator A A' 1) (JA : AtlasPseudodifferentialOperator A' A 1)
      (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelGraphRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        finish A A' hA hA' QA JA hQA hJA →
      HasAssociatedGradedKernelCoreRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        finish A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA hactual
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) := pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') := pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit U) := pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit U') := pullbackTensorTotalTopology πS E' D'
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  dsimp only [HasAssociatedGradedKernelGraphRealizationInAtlas,
    HasAssociatedGradedKernelCoreRealizationInAtlas, associatedGradedKernelCoreAtlasComparison,
    associatedGradedKernelCoreAtlasOperatorPrefix, associatedGradedKernelCoreAtlasComparisonPrefix,
    associatedGradedKernelAtlasComparison, associatedGradedKernelAtlasCallback, id] at hactual ⊢
  refine HasNativeGradedKernelComparison.toCore _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ ?_ ?_ hactual
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer
  · intro before after transfer hbefore
    exact HasLocalAdjointWitness.map_conclusion hbefore transfer


include hk hk' in
/-- The graded Green pair retains smooth crossing, finite kernels and the coefficient index. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_gradedIndexCore
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQell : Q.IsElliptic)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Bpres : SmoothBundlePresentation (n := n) (r := a) E)
    (Bpres' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Bpres.size → B) (b' : Fin Bpres'.size → B)
    (hb : ∀ j, tsupport (Bpres.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hb' : ∀ j, tsupport (Bpres'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    let JA := (Q.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    ∃ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedGradedKernelCoreRealizationInAtlas S E F F' σ σ' k k' E' C₀ h h' ν hν
        (HasAssociatedGradedKernelRangeIndexData S E F F' σ σ' hσ hσ' E' C₀ ν Q hQell hQ)
        A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA
  obtain ⟨hQA, hJA, hactual⟩ := C₀.exists_associated_gradedIndexSummary
    S E F F' σ σ' hσ hσ' k k' hk hk' E' hC h h' ν hν Q hQell hQ
    L₀ L₁ Bpres Bpres' b b' hb hb'
  exact ⟨hQA, hJA, associatedGradedKernelCore_of_graph S E F F' σ σ' k k' E' C₀ h h' ν hν
    _ A A' hA hA' QA JA hQA hJA hactual⟩

end AtiyahSinger
