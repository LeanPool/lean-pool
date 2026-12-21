/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCoefficientEllipticity
public import LeanPool.AtiyahSinger.Analysis.AssociatedKernelL2Embedding
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalKernelRealization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalVerticalCommutation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalGreenIdentity
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalL2Realization
public import LeanPool.AtiyahSinger.Analysis.AtlasNativeEllipticConjugate
public import LeanPool.AtiyahSinger.Analysis.ClosedJointGreenBound
public import LeanPool.AtiyahSinger.Analysis.EquivariantGreenAtlasData
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasCovariantSobolev
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereTensorMetric

/-!
# Associated Green maps and coefficient-kernel comparison

Public module ID: M0158.

An elliptic equivariant sphere PDO and elliptic base localization yield
sphere Green data and a kernel projection. In the supplied compatible
models, their vertical L² extensions and coefficient evaluation isometries
compare the joint graph closure with the native coefficient PDO. The
coefficient conjugate remains elliptic, giving an explicit joint-kernel
equivalence, a bound on its orthogonal complement, closed range and a
finite-dimensional kernel.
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

/-- The tensor total-space topology of a pulled-back bundle and a bundle on the total base. -/
@[instance_reducible]
def pullbackTensorTotalTopology {Base Total : Type*} [TopologicalSpace Total]
    (projection : Total → Base) (E : Base → Type*) (D : Total → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)] [TopologicalSpace (TotalSpace Unit D)] :
    TopologicalSpace (TotalSpace Unit (fun z ↦ E (projection z) ⊗[ℂ] D z)) :=
  tensorTopology (E := projection *ᵖ E) (F := D)

/-- A smooth native bundle comparison preserving the specified fiber pairing. -/
structure NativeGreenMetricModel
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)]
    (A : SmoothComplexBundleAtlas (n := m) E) (l : ContinuousHermitianMetric E) where
  /-- The supplied native bundle. -/
  bundle : SmoothFiniteComplexBundle (n := m) M
  /-- The supplied native metric. -/
  metric : SmoothHermitianMetric (n := m) (r := bundle.rank) bundle.Fiber
  /-- The smooth comparison to the native model. -/
  comparison : SmoothAtlasNativeComparison A bundle
  /-- The comparison preserves the original pairing on every fiber. -/
  pairing : IsAtlasNativeMetricTransport l bundle comparison.iso metric

/-- The map into the metric completion uses the prescribed section comparison. -/
def NativeGreenMetricModel.toL2
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsSmoothPositiveMeasure (n := m) μ]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)]
    {A : SmoothComplexBundleAtlas (n := m) E} {l : ContinuousHermitianMetric E}
    (model : NativeGreenMetricModel A l) : A.smoothSections →ₗ[ℂ] model.metric.L2SectionSpace μ :=
  (model.metric.smoothToL2 μ).comp
    (SmoothAtlasNativeComparison.sectionEquiv A model.bundle model.comparison).toLinearMap

/-- Evaluate into the specified native metric models. -/
theorem HasNativeGreenEvaluation.specialize_models {n m : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {S : Base → Type*} {T : Total → Type*}
    [∀ b, AddCommGroup (S b)] [∀ b, Module ℂ (S b)] [TopologicalSpace (TotalSpace Unit S)]
    [∀ z, AddCommGroup (T z)] [∀ z, Module ℂ (T z)] [TopologicalSpace (TotalSpace Unit T)]
    (AC : SmoothComplexBundleAtlas (n := n) S) (AT : SmoothComplexBundleAtlas (n := m) T)
    (c : ContinuousHermitianMetric S) (l : ContinuousHermitianMetric T)
    (Φ : AC.smoothSections →ₗ[ℂ] AT.smoothSections)
    (modelC : NativeGreenMetricModel AC c) (modelT : NativeGreenMetricModel AT l)
    (h : HasNativeGreenEvaluation μ η AC AT c l Φ) :
    ∃ j : modelC.metric.L2SectionSpace μ →ₗᵢ[ℂ] modelT.metric.L2SectionSpace η,
      ∀ u, j (modelC.toL2 μ u) = modelT.toL2 η (Φ u) := by
  let := modelTopology (EuclideanSpace ℂ (Fin modelC.bundle.rank)) modelC.bundle.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin modelT.bundle.rank)) modelT.bundle.Fiber
  exact h modelC.bundle modelT.bundle modelC.metric modelT.metric
    modelC.comparison.iso modelT.comparison.iso modelC.comparison.smooth_to_native
    modelC.comparison.smooth_from_native modelT.comparison.smooth_to_native
    modelT.comparison.smooth_from_native modelC.pairing modelT.pairing

private theorem HasNativeAtlasL2Estimate.specialize_models
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    {l : ContinuousHermitianMetric E} {l' : ContinuousHermitianMetric F}
    (left : NativeGreenMetricModel A l) (right : NativeGreenMetricModel B l')
    {estimate : ∀ {Input Output : Type _}
      [NormedAddCommGroup Input] [NormedAddCommGroup Output]
      [NormedSpace ℂ Input] [NormedSpace ℂ Output],
      (A.smoothSections →ₗ[ℂ] Input) → (B.smoothSections →ₗ[ℂ] Output) → Prop}
    (h : HasNativeAtlasL2Estimate A B l l' estimate) :
    estimate (left.toL2 η) (right.toL2 η) := by
  let := modelTopology (EuclideanSpace ℂ (Fin left.bundle.rank)) left.bundle.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin right.bundle.rank)) right.bundle.Fiber
  exact h left.bundle right.bundle left.metric right.metric η
    left.comparison.iso left.comparison.smooth_to_native left.comparison.smooth_from_native
    right.comparison.iso right.comparison.smooth_to_native right.comparison.smooth_from_native
    left.pairing right.pairing

/-- Realize a section operator on the specified native metric completions. -/
theorem HasNativeAtlasL2Estimate.specialize_operator
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E F : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    {A : SmoothComplexBundleAtlas (n := m) E} {B : SmoothComplexBundleAtlas (n := m) F}
    {l : ContinuousHermitianMetric E} {l' : ContinuousHermitianMetric F}
    (left : NativeGreenMetricModel A l) (right : NativeGreenMetricModel B l')
    (V : A.smoothSections →ₗ[ℂ] B.smoothSections)
    (h : HasNativeAtlasL2Estimate A B l l' (fun i o ↦ HasLinearMapCompletionRealization i o V)) :
    HasLinearMapCompletionRealization (left.toL2 η) (right.toL2 η) V :=
  HasNativeAtlasL2Estimate.specialize_models η left right
    (estimate := fun i o ↦ HasLinearMapCompletionRealization i o V) h

/-- The native coefficient kernel, the joint graph kernel, and the closed-range estimate. -/
def HasNativeGreenKernelRange
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsSmoothPositiveMeasure (n := m) μ]
    (N₀ N₁ : SmoothFiniteComplexBundle (n := m) M)
    {Coefficient₀ Coefficient₁ Source Target : Type*}
    [AddCommGroup Coefficient₀] [Module ℂ Coefficient₀]
    [AddCommGroup Coefficient₁] [Module ℂ Coefficient₁]
    [NormedAddCommGroup Source] [InnerProductSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (S₀ : Coefficient₀ ≃ₗ[ℂ] smoothSections (n := m) (r := N₀.rank) N₀.Fiber)
    (S₁ : Coefficient₁ ≃ₗ[ℂ] smoothSections (n := m) (r := N₁.rank) N₁.Fiber)
    (Pc : Coefficient₀ →ₗ[ℂ] Coefficient₁) (R : Source →ₗ.[ℂ] Target)
    (realize : Coefficient₀ → Source) : Prop :=
  ∃ Pn : PseudodifferentialOperator (n := m) (r := N₀.rank) (q := N₁.rank)
      N₀.Fiber N₁.Fiber μ 1,
    Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap) ∧ Pn.IsElliptic ∧
    ∃ κ : Pn.toLinearMap.ker ≃ₗ[ℂ] R.ker,
      (∀ u, (κ u).val = realize (S₀.symm u.val)) ∧
      ∃ c : ℝ, 0 ≤ c ∧
        (∀ u : R.domain, (u : Source) ∈ R.ker.orthogonal → ‖(u : Source)‖ ≤ c * ‖R u‖) ∧
        IsClosed (R.toFun.range : Set Target) ∧ FiniteDimensional ℂ R.ker

/-- Identify the comparison with any representative of the same native smooth map. -/
theorem HasNativeGreenKernelRange.for_operator
    {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsSmoothPositiveMeasure (n := m) μ]
    (N₀ N₁ : SmoothFiniteComplexBundle (n := m) M)
    {Coefficient₀ Coefficient₁ Source Target : Type*}
    [AddCommGroup Coefficient₀] [Module ℂ Coefficient₀]
    [AddCommGroup Coefficient₁] [Module ℂ Coefficient₁]
    [NormedAddCommGroup Source] [InnerProductSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (S₀ : Coefficient₀ ≃ₗ[ℂ] smoothSections (n := m) (r := N₀.rank) N₀.Fiber)
    (S₁ : Coefficient₁ ≃ₗ[ℂ] smoothSections (n := m) (r := N₁.rank) N₁.Fiber)
    (Pc : Coefficient₀ →ₗ[ℂ] Coefficient₁) (R : Source →ₗ.[ℂ] Target)
    (realize : Coefficient₀ → Source)
    (Pn : PseudodifferentialOperator (n := m) (r := N₀.rank) (q := N₁.rank)
      N₀.Fiber N₁.Fiber μ 1)
    (hPn : Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap))
    (h : HasNativeGreenKernelRange μ N₀ N₁ S₀ S₁ Pc R realize) :
    ∃ κ : Pn.toLinearMap.ker ≃ₗ[ℂ] R.ker,
      (∀ u, (κ u).val = realize (S₀.symm u.val)) ∧
      ∃ c : ℝ, 0 ≤ c ∧
        (∀ u : R.domain, (u : Source) ∈ R.ker.orthogonal → ‖(u : Source)‖ ≤ c * ‖R u‖) ∧
        IsClosed (R.toFun.range : Set Target) ∧ FiniteDimensional ℂ R.ker := by
  obtain ⟨P, hP, _, result⟩ := h
  have heq : P = Pn := by
    have hs := hP.trans hPn.symm
    clear hP hPn result
    cases P
    cases Pn
    cases hs
    rfl
  exact heq ▸ result

/-- The comparison is required for the closure of the given smooth joint graph. -/
def HasGreenKernelOfJointGraph
    {T₀ T₁ T₂ L₀ L₁ L₂ : Type*}
    [AddCommGroup T₀] [Module ℂ T₀] [AddCommGroup T₁] [Module ℂ T₁]
    [AddCommGroup T₂] [Module ℂ T₂]
    [NormedAddCommGroup L₀] [NormedSpace ℂ L₀] [NormedAddCommGroup L₁] [NormedSpace ℂ L₁]
    [NormedAddCommGroup L₂] [NormedSpace ℂ L₂]
    (i₀ : T₀ →ₗ[ℂ] L₀) (i₁ : T₁ →ₗ[ℂ] L₁) (i₂ : T₂ →ₗ[ℂ] L₂)
    (H : T₀ →ₗ[ℂ] T₁) (V : T₀ →ₗ[ℂ] T₂)
    (comparison : (L₀ →ₗ.[ℂ] (L₁ × L₂)) → Prop) : Prop :=
  ∀ R : L₀ →ₗ.[ℂ] (L₁ × L₂),
    R.graph = (i₀.prod ((i₁.comp H).prod (i₂.comp V))).range.topologicalClosure → comparison R

/-- The coefficient sections identified with the kernel of the prescribed vertical operator. -/
def AtlasCoefficientKernelEquiv {n m : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    {C : Base → Type*} {E F : Total → Type*}
    [∀ b, AddCommGroup (C b)] [∀ b, Module ℂ (C b)] [TopologicalSpace (TotalSpace Unit C)]
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)] [TopologicalSpace (TotalSpace Unit F)]
    (coefficient : SmoothComplexBundleAtlas (n := n) C)
    (source : SmoothComplexBundleAtlas (n := m) E) (target : SmoothComplexBundleAtlas (n := m) F)
    (operator : source.smoothSections →ₗ[ℂ] target.smoothSections) : Type _ :=
  coefficient.smoothSections ≃ₗ[ℂ] operator.ker

/-- Apply the underlying linear equivalence to an original coefficient section. -/
instance atlasCoefficientKernelEquivCoeFun {n m : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    {C : Base → Type*} {E F : Total → Type*}
    [∀ b, AddCommGroup (C b)] [∀ b, Module ℂ (C b)] [TopologicalSpace (TotalSpace Unit C)]
    [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [TopologicalSpace (TotalSpace Unit E)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)] [TopologicalSpace (TotalSpace Unit F)]
    (coefficient : SmoothComplexBundleAtlas (n := n) C)
    (source : SmoothComplexBundleAtlas (n := m) E) (target : SmoothComplexBundleAtlas (n := m) F)
    (operator : source.smoothSections →ₗ[ℂ] target.smoothSections) :
    CoeFun (AtlasCoefficientKernelEquiv coefficient source target operator)
      (fun _ ↦ coefficient.smoothSections → operator.ker) where
  coe e := e.toFun

/-- The graph and coefficient kernels use the same specified atlas and native metric models. -/
def HasGreenMetricKernelComparison {n m : ℕ} {Base Total : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {S₀ S₁ : Base → Type*} {T₀ T₁ T₂ T₃ : Total → Type*}
    [∀ z, AddCommGroup (S₀ z)] [∀ z, Module ℂ (S₀ z)] [TopologicalSpace (TotalSpace Unit S₀)]
    [∀ z, AddCommGroup (S₁ z)] [∀ z, Module ℂ (S₁ z)] [TopologicalSpace (TotalSpace Unit S₁)]
    [∀ z, AddCommGroup (T₀ z)] [∀ z, Module ℂ (T₀ z)] [TopologicalSpace (TotalSpace Unit T₀)]
    [∀ z, AddCommGroup (T₁ z)] [∀ z, Module ℂ (T₁ z)] [TopologicalSpace (TotalSpace Unit T₁)]
    [∀ z, AddCommGroup (T₂ z)] [∀ z, Module ℂ (T₂ z)] [TopologicalSpace (TotalSpace Unit T₂)]
    [∀ z, AddCommGroup (T₃ z)] [∀ z, Module ℂ (T₃ z)] [TopologicalSpace (TotalSpace Unit T₃)]
    (A₀ : SmoothComplexBundleAtlas (n := m) T₀) (A₁ : SmoothComplexBundleAtlas (n := m) T₁)
    (A₂ : SmoothComplexBundleAtlas (n := m) T₂) (A₃ : SmoothComplexBundleAtlas (n := m) T₃)
    (C₀ : SmoothComplexBundleAtlas (n := n) S₀) (C₁ : SmoothComplexBundleAtlas (n := n) S₁)
    (H : A₀.smoothSections →ₗ[ℂ] A₁.smoothSections)
    (V : A₀.smoothSections →ₗ[ℂ] A₂.smoothSections)
    (V' : A₁.smoothSections →ₗ[ℂ] A₃.smoothSections)
    (Pc : C₀.smoothSections →ₗ[ℂ] C₁.smoothSections)
    (paired₀ : ContinuousHermitianMetric T₀ → Prop) (paired₁ : ContinuousHermitianMetric T₁ → Prop)
    (gram₀ : ContinuousHermitianMetric S₀ → Prop) (gram₁ : ContinuousHermitianMetric S₁ → Prop)
    (finish : ((AtlasCoefficientKernelEquiv C₀ A₀ A₂ V) →
      (AtlasCoefficientKernelEquiv C₁ A₁ A₃ V') → Prop) → Prop) : Prop :=
  ∀ (_Γ₀ : AtlasBundlePresentation A₀) (_Γ₁ : AtlasBundlePresentation A₁)
    (_Γ₂ : AtlasBundlePresentation A₂)
    (l₀ : ContinuousHermitianMetric T₀) (l₁ : ContinuousHermitianMetric T₁)
    (l₂ : ContinuousHermitianMetric T₂)
    (c₀ : ContinuousHermitianMetric S₀) (c₁ : ContinuousHermitianMetric S₁)
    (modelC₀ : NativeGreenMetricModel C₀ c₀) (modelC₁ : NativeGreenMetricModel C₁ c₁)
    (modelT₀ : NativeGreenMetricModel A₀ l₀) (modelT₁ : NativeGreenMetricModel A₁ l₁)
    (modelT₂ : NativeGreenMetricModel A₂ l₂),
    A₀.IsSmoothHermitianMetric l₀ → A₁.IsSmoothHermitianMetric l₁ →
    A₂.IsSmoothHermitianMetric l₂ → paired₀ l₀ → paired₁ l₁ → gram₀ c₀ → gram₁ c₁ →
    let S₀ := SmoothAtlasNativeComparison.sectionEquiv C₀ modelC₀.bundle modelC₀.comparison
    let S₁ := SmoothAtlasNativeComparison.sectionEquiv C₁ modelC₁.bundle modelC₁.comparison
    let i₀ := modelT₀.toL2 η
    let i₁ := modelT₁.toL2 η
    let i₂ := modelT₂.toL2 η
    HasGreenKernelOfJointGraph i₀ i₁ i₂ H V (fun R ↦ finish
      (fun Φ _ ↦ HasNativeGreenKernelRange μ modelC₀.bundle modelC₁.bundle S₀ S₁ Pc R
        (fun u ↦ i₀ (Φ u).val)))

private theorem HasGreenMetricKernelComparison.of_kernel_evaluation
    {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {S₀ S₁ : Base → Type*} {T₀ T₁ T₂ T₃ : Total → Type*}
    [∀ z, AddCommGroup (S₀ z)] [∀ z, Module ℂ (S₀ z)] [TopologicalSpace (TotalSpace Unit S₀)]
    [∀ z, AddCommGroup (S₁ z)] [∀ z, Module ℂ (S₁ z)] [TopologicalSpace (TotalSpace Unit S₁)]
    [∀ z, AddCommGroup (T₀ z)] [∀ z, Module ℂ (T₀ z)] [TopologicalSpace (TotalSpace Unit T₀)]
    [∀ z, AddCommGroup (T₁ z)] [∀ z, Module ℂ (T₁ z)] [TopologicalSpace (TotalSpace Unit T₁)]
    [∀ z, AddCommGroup (T₂ z)] [∀ z, Module ℂ (T₂ z)] [TopologicalSpace (TotalSpace Unit T₂)]
    [∀ z, AddCommGroup (T₃ z)] [∀ z, Module ℂ (T₃ z)] [TopologicalSpace (TotalSpace Unit T₃)]
    (A₀ : SmoothComplexBundleAtlas (n := m) T₀) (A₁ : SmoothComplexBundleAtlas (n := m) T₁)
    (A₂ : SmoothComplexBundleAtlas (n := m) T₂) (A₃ : SmoothComplexBundleAtlas (n := m) T₃)
    (C₀ : SmoothComplexBundleAtlas (n := n) S₀) (C₁ : SmoothComplexBundleAtlas (n := n) S₁)
    (H : A₀.smoothSections →ₗ[ℂ] A₁.smoothSections)
    (V : A₀.smoothSections →ₗ[ℂ] A₂.smoothSections)
    (V' : A₁.smoothSections →ₗ[ℂ] A₃.smoothSections)
    (Pc : C₀.smoothSections →ₗ[ℂ] C₁.smoothSections)
    (paired₀ : ContinuousHermitianMetric T₀ → Prop) (paired₁ : ContinuousHermitianMetric T₁ → Prop)
    (gram₀ : ContinuousHermitianMetric S₀ → Prop) (gram₁ : ContinuousHermitianMetric S₁ → Prop)
    (evaluation : Evaluation → Prop)
    (sourceValues : Evaluation → (AtlasCoefficientKernelEquiv C₀ A₀ A₂ V) → Prop)
    (targetValues : Evaluation → (AtlasCoefficientKernelEquiv C₁ A₁ A₃ V') → Prop)
    (kernel : HasCoefficientKernelEvaluation evaluation sourceValues targetValues
      (fun Φ Ψ ↦ ∀ u, H (Φ u).val = (Ψ (Pc u)).val))
    (complete : HasGreenMetricKernelComparison μ η A₀ A₁ A₂ A₃ C₀ C₁ H V V' Pc
      paired₀ paired₁ gram₀ gram₁
      (fun conclusion ↦ ∀ ev Φ Ψ, evaluation ev → sourceValues ev Φ → targetValues ev Ψ →
        (∀ u, H (Φ u).val = (Ψ (Pc u)).val) → conclusion Φ Ψ)) :
    HasGreenMetricKernelComparison μ η A₀ A₁ A₂ A₃ C₀ C₁ H V V' Pc paired₀ paired₁ gram₀ gram₁
      (HasCoefficientKernelEvaluation evaluation sourceValues targetValues) := by
  intro Γ₀ Γ₁ Γ₂ l₀ l₁ l₂ c₀ c₁ modelC₀ modelC₁ modelT₀ modelT₁ modelT₂
    hl₀ hl₁ hl₂ hpure₀ hpure₁ hgram₀ hgram₁ S₀ S₁ i₀ i₁ i₂ R hR
  apply HasCoefficientKernelEvaluation.map_conclusion
  · exact kernel
  exact complete Γ₀ Γ₁ Γ₂ l₀ l₁ l₂ c₀ c₁ modelC₀ modelC₁ modelT₀ modelT₁ modelT₂
    hl₀ hl₁ hl₂ hpure₀ hpure₁ hgram₀ hgram₁ R hR

/-- A Green splitting and the coefficient intertwining identify the joint graph kernel. -/
theorem exists_nativeCoefficientGreenKernel {n : ℕ} {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (NC₀ NC₁ : SmoothFiniteComplexBundle (n := n) B)
    (kC₀ : SmoothHermitianMetric (n := n) (r := NC₀.rank) NC₀.Fiber)
    (kC₁ : SmoothHermitianMetric (n := n) (r := NC₁.rank) NC₁.Fiber)
    {Coefficient₀ Coefficient₁ Section₀ Section₁ Section₂ Hilbert₀ Hilbert₁ Hilbert₂ : Type*}
    [AddCommGroup Coefficient₀] [Module ℂ Coefficient₀]
    [AddCommGroup Coefficient₁] [Module ℂ Coefficient₁]
    [AddCommGroup Section₀] [Module ℂ Section₀] [AddCommGroup Section₁] [Module ℂ Section₁]
    [AddCommGroup Section₂] [Module ℂ Section₂]
    [NormedAddCommGroup Hilbert₀] [InnerProductSpace ℂ Hilbert₀] [CompleteSpace Hilbert₀]
    [NormedAddCommGroup Hilbert₁] [NormedSpace ℂ Hilbert₁] [CompleteSpace Hilbert₁]
    [NormedAddCommGroup Hilbert₂] [NormedSpace ℂ Hilbert₂] [CompleteSpace Hilbert₂]
    (S₀ : Coefficient₀ ≃ₗ[ℂ] smoothSections (n := n) (r := NC₀.rank) NC₀.Fiber)
    (S₁ : Coefficient₁ ≃ₗ[ℂ] smoothSections (n := n) (r := NC₁.rank) NC₁.Fiber)
    (H : Section₀ →ₗ[ℂ] Section₁) (V : Section₀ →ₗ[ℂ] Section₂)
    (J₀ : Section₀ →ₗ[ℂ] Section₀) (J₁ : Section₁ →ₗ[ℂ] Section₁)
    (G₀ : Section₂ →ₗ[ℂ] Section₀)
    (Φ : Coefficient₀ ≃ₗ[ℂ] V.ker) (Ψ : Coefficient₁ →ₗ[ℂ] Section₁)
    (Pc : Coefficient₀ →ₗ[ℂ] Coefficient₁)
    (Pn : PseudodifferentialOperator (n := n) (r := NC₀.rank) (q := NC₁.rank)
      NC₀.Fiber NC₁.Fiber μ 1)
    (hPn : Pn.toLinearMap = S₁.toLinearMap.comp (Pc.comp S₀.symm.toLinearMap))
    (hEll : Pn.IsElliptic)
    (hH : ∀ u, H (Φ u).val = Ψ (Pc u))
    (hJker : ∀ s, J₀ s ∈ V.ker) (hcommute : ∀ s, J₁ (H s) = H (J₀ s))
    (hgreen : ∀ s, G₀ (V s) = s - J₀ s)
    (i₀ : Section₀ →ₗ[ℂ] Hilbert₀) (i₁ : Section₁ →ₗ[ℂ] Hilbert₁)
    (i₂ : Section₂ →ₗ[ℂ] Hilbert₂) (hi₀ : Function.Injective i₀)
    (R : Hilbert₀ →ₗ.[ℂ] (Hilbert₁ × Hilbert₂))
    (hR : R.graph = (i₀.prod ((i₁.comp H).prod (i₂.comp V))).range.topologicalClosure)
    (P₀ : Hilbert₀ →L[ℂ] Hilbert₀) (P₁ : Hilbert₁ →L[ℂ] Hilbert₁) (G₁ : Hilbert₂ →L[ℂ] Hilbert₀)
    (hP₀ : ∀ s, P₀ (i₀ s) = i₀ (J₀ s)) (hP₁ : ∀ s, P₁ (i₁ s) = i₁ (J₁ s))
    (hG₁ : ∀ s, G₁ (i₂ s) = i₀ (G₀ s))
    (e₀ : kC₀.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₀) (e₁ : kC₁.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₁)
    (he₀ : ∀ u, e₀ (kC₀.smoothToL2 μ (S₀ u)) = i₀ (Φ u).val)
    (he₁ : ∀ u, e₁ (kC₁.smoothToL2 μ (S₁ u)) = i₁ (Ψ u)) :
    HasNativeGreenKernelRange μ NC₀ NC₁ S₀ S₁ Pc R (fun u ↦ i₀ (Φ u).val) := by
  let L := Pn.metricL2ClosedRealization kC₀ kC₁
  have hL := Pn.metricL2ClosedRealization_realization kC₀ kC₁
  have hcoefficient (u : Coefficient₀) : Pn.toLinearMap (S₀ u) =
      S₁ (Pc u) := by
    rw [hPn]
    change S₁ (Pc (S₀.symm (S₀ u))) = _
    rw [S₀.symm_apply_apply]
  have hsmoothGraph (u : smoothSections (n := n) (r := NC₀.rank) NC₀.Fiber) :
      (kC₀.smoothToL2 μ u, kC₁.smoothToL2 μ (Pn.toLinearMap u)) ∈ L.graph := by
    rw [hL.1]
    apply (Pn.metricL2SmoothCore kC₀ kC₁).graph.le_topologicalClosure
    let f := LinearEquiv.ofInjective (kC₀.smoothToL2 μ) (kC₀.smoothToL2_injective μ)
    exact (Pn.metricL2SmoothCore kC₀ kC₁).mem_graph_iff.mpr
      ⟨f u, rfl, congrArg (fun w ↦ kC₁.smoothToL2 μ (Pn.toLinearMap w))
        (f.symm_apply_apply u)⟩
  -- Projection and horizontal commutation give the graph of this same coefficient operator.
  have hproject (s : Section₀) : (P₀ (i₀ s), P₁ (i₁ (H s))) ∈
      L.graph.map (e₀.toLinearMap.prodMap e₁.toLinearMap) := by
    let c := Φ.symm ⟨J₀ s, hJker s⟩
    have hvalue : (Φ c).val = J₀ s := congrArg Subtype.val (Φ.apply_symm_apply _)
    refine ⟨(kC₀.smoothToL2 μ (S₀ c), kC₁.smoothToL2 μ (Pn.toLinearMap (S₀ c))),
      hsmoothGraph (S₀ c), ?_⟩
    apply Prod.ext
    · change e₀ (kC₀.smoothToL2 μ (S₀ c)) = P₀ (i₀ s)
      rw [he₀, hvalue, hP₀]
    · change e₁ (kC₁.smoothToL2 μ (Pn.toLinearMap (S₀ c))) = P₁ (i₁ (H s))
      rw [hcoefficient, he₁, ← hH, hvalue, hP₁, hcommute]
  have hsplit (s : Section₀) : P₀ (i₀ s) = i₀ s - G₁ (i₂ (V s)) := by
    rw [hP₀, hG₁, hgreen, map_sub]
    abel
  have hreduce : R.ker ≤ L.ker.map e₀.toLinearMap :=
    ker_le_map_of_closedJointGreenSplitting i₀ (i₁.comp H) (i₂.comp V) R hR L hL.2.1
      e₀ e₁ P₀ P₁ G₁ hsplit hproject
  -- Native elliptic regularity identifies the original closed coefficient zeros with smooth zeros.
  obtain ⟨ec, _, hec, _⟩ := Pn.exists_metricL2ClosedRealization_kernel_cokernel_equiv kC₀ kC₁ hEll
  let f₀ : Pn.toLinearMap.ker →ₗ[ℂ] Hilbert₀ :=
    i₀.comp (V.ker.subtype.comp (Φ.toLinearMap.comp
      (S₀.symm.toLinearMap.comp Pn.toLinearMap.ker.subtype)))
  have hf₀ (u : Pn.toLinearMap.ker) : f₀ u ∈ R.ker := by
    have hz : Pc (S₀.symm u.val) = 0 := by
      apply S₁.injective
      rw [S₁.map_zero]
      have hvalue := congrArg (fun f ↦ f u.val) hPn
      exact hvalue.symm.trans u.property
    have hHz : H (Φ (S₀.symm u.val)).val = 0 :=
      (hH (S₀.symm u.val)).trans
        ((congrArg Ψ hz).trans Ψ.map_zero)
    have hVz : V (Φ (S₀.symm u.val)).val = 0 := (Φ (S₀.symm u.val)).property
    have hgraph : (f₀ u, (0, 0)) ∈ R.graph := by
      rw [hR]
      apply Submodule.le_topologicalClosure
      refine ⟨(Φ (S₀.symm u.val)).val, ?_⟩
      exact Prod.ext rfl (Prod.ext ((congrArg i₁ hHz).trans i₁.map_zero)
        ((congrArg i₂ hVz).trans i₂.map_zero))
    obtain ⟨v, hv, hzero⟩ := R.mem_graph_iff.mp hgraph
    exact R.mem_ker_iff.mpr ⟨v, hv.symm, hzero⟩
  let fk := f₀.codRestrict R.ker hf₀
  have hbij : Function.Bijective fk := by
    constructor
    · intro u v huv
      apply Subtype.ext
      apply S₀.symm.injective
      apply Φ.injective
      apply Subtype.ext
      exact hi₀ (congrArg Subtype.val huv)
    · intro x
      obtain ⟨c, hc, hcx⟩ := hreduce x.property
      obtain ⟨u, hu⟩ := ec.surjective ⟨c, hc⟩
      have huc : kC₀.smoothToL2 μ u.val = c :=
        (hec u).symm.trans (congrArg Subtype.val hu)
      have hsame : e₀ (kC₀.smoothToL2 μ u.val) = i₀ (Φ (S₀.symm u.val)).val :=
        (congrArg (fun w ↦ e₀ (kC₀.smoothToL2 μ w))
          (S₀.apply_symm_apply u.val).symm).trans (he₀ (S₀.symm u.val))
      refine ⟨u, Subtype.ext ?_⟩
      exact hsame.symm.trans ((congrArg e₀ huc).trans hcx)
  let κ := LinearEquiv.ofBijective fk hbij
  have hκ (u : Pn.toLinearMap.ker) : (κ u).val = i₀ (Φ (S₀.symm u.val)).val := rfl
  refine ⟨Pn, hPn, hEll, κ, hκ, ?_⟩
  -- The reverse kernel inclusion uses the same native smooth/closed map and the same kappa.
  have hkernel : L.ker.map e₀.toLinearMap ≤ R.ker := by
    rintro x ⟨c, hc, rfl⟩
    obtain ⟨u, hu⟩ := ec.surjective ⟨c, hc⟩
    have huc : kC₀.smoothToL2 μ u.val = c :=
      (hec u).symm.trans (congrArg Subtype.val hu)
    have hsame : e₀ (kC₀.smoothToL2 μ u.val) = i₀ (Φ (S₀.symm u.val)).val :=
      (congrArg (fun w ↦ e₀ (kC₀.smoothToL2 μ w))
        (S₀.apply_symm_apply u.val).symm).trans (he₀ (S₀.symm u.val))
    have heq : e₀ c = (κ u).val :=
      (congrArg e₀ huc.symm).trans (hsame.trans (hκ u).symm)
    change e₀ c ∈ R.ker
    rw [heq]
    exact (κ u).property
  have hFred := Pn.closed_range_finite_metricL2ClosedRealization kC₀ kC₁ hEll
  let : FiniteDimensional ℂ L.ker := hFred.2.1
  exact exists_closedJointGreenBound i₀ (i₁.comp H) (i₂.comp V) R hR L hL.2.1 hL.2.2
    hFred.1 e₀ e₁ P₀ P₁ G₁ hsplit hproject hkernel


private theorem exists_nativeCoefficientGreenKernel_of_models
    {n : ℕ} {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [T2Space B] [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    {C₀ C₁ : B → Type*}
    [∀ z, AddCommGroup (C₀ z)] [∀ z, Module ℂ (C₀ z)]
    [∀ z, AddCommGroup (C₁ z)] [∀ z, Module ℂ (C₁ z)]
    [TopologicalSpace (TotalSpace Unit C₀)] [TopologicalSpace (TotalSpace Unit C₁)]
    (AC : SmoothComplexBundleAtlas (n := n) C₀)
    (AC' : SmoothComplexBundleAtlas (n := n) C₁)
    (c₀ : ContinuousHermitianMetric C₀) (c₁ : ContinuousHermitianMetric C₁)
    (modelC₀ : NativeGreenMetricModel AC c₀) (modelC₁ : NativeGreenMetricModel AC' c₁)
    {Section₀ Section₁ Section₂ Hilbert₀ Hilbert₁ Hilbert₂ : Type*}
    [AddCommGroup Section₀] [Module ℂ Section₀] [AddCommGroup Section₁] [Module ℂ Section₁]
    [AddCommGroup Section₂] [Module ℂ Section₂]
    [NormedAddCommGroup Hilbert₀] [InnerProductSpace ℂ Hilbert₀] [CompleteSpace Hilbert₀]
    [NormedAddCommGroup Hilbert₁] [NormedSpace ℂ Hilbert₁] [CompleteSpace Hilbert₁]
    [NormedAddCommGroup Hilbert₂] [NormedSpace ℂ Hilbert₂] [CompleteSpace Hilbert₂]
    (H : Section₀ →ₗ[ℂ] Section₁) (V : Section₀ →ₗ[ℂ] Section₂)
    (J₀ : Section₀ →ₗ[ℂ] Section₀) (J₁ : Section₁ →ₗ[ℂ] Section₁)
    (G₀ : Section₂ →ₗ[ℂ] Section₀)
    (Φ : AC.smoothSections ≃ₗ[ℂ] V.ker) (Ψ : AC'.smoothSections →ₗ[ℂ] Section₁)
    (Pc : AtlasPseudodifferentialOperator AC AC' 1) (hPc : Pc.IsElliptic)
    (hH : ∀ u, H (Φ u).val = Ψ (Pc.toLinearMap u))
    (hJker : ∀ s, J₀ s ∈ V.ker) (hcommute : ∀ s, J₁ (H s) = H (J₀ s))
    (hgreen : ∀ s, G₀ (V s) = s - J₀ s)
    (i₀ : Section₀ →ₗ[ℂ] Hilbert₀) (i₁ : Section₁ →ₗ[ℂ] Hilbert₁)
    (i₂ : Section₂ →ₗ[ℂ] Hilbert₂) (hi₀ : Function.Injective i₀)
    (R : Hilbert₀ →ₗ.[ℂ] (Hilbert₁ × Hilbert₂))
    (hR : R.graph = (i₀.prod ((i₁.comp H).prod (i₂.comp V))).range.topologicalClosure)
    (P₀ : Hilbert₀ →L[ℂ] Hilbert₀) (P₁ : Hilbert₁ →L[ℂ] Hilbert₁) (G₁ : Hilbert₂ →L[ℂ] Hilbert₀)
    (hP₀ : ∀ s, P₀ (i₀ s) = i₀ (J₀ s)) (hP₁ : ∀ s, P₁ (i₁ s) = i₁ (J₁ s))
    (hG₁ : ∀ s, G₁ (i₂ s) = i₀ (G₀ s))
    (e₀ : modelC₀.metric.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₀)
    (e₁ : modelC₁.metric.L2SectionSpace μ →ₗᵢ[ℂ] Hilbert₁)
    (he₀ : ∀ u, e₀ (modelC₀.toL2 μ u) = i₀ (Φ u).val)
    (he₁ : ∀ u, e₁ (modelC₁.toL2 μ u) = i₁ (Ψ u)) :
    HasNativeGreenKernelRange μ modelC₀.bundle modelC₁.bundle
      (SmoothAtlasNativeComparison.sectionEquiv AC modelC₀.bundle modelC₀.comparison)
      (SmoothAtlasNativeComparison.sectionEquiv AC' modelC₁.bundle modelC₁.comparison)
      Pc.toLinearMap R (fun u ↦ i₀ (Φ u).val) := by
  classical
  let NC₀ := modelC₀.bundle
  let NC₁ := modelC₁.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin NC₀.rank)) NC₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin NC₁.rank)) NC₁.Fiber
  let S₀ := SmoothAtlasNativeComparison.sectionEquiv AC NC₀ modelC₀.comparison
  let S₁ := SmoothAtlasNativeComparison.sectionEquiv AC' NC₁ modelC₁.comparison
  have conjugate := Pc.exists_elliptic_native_conjugate (μ := μ) hPc NC₀ NC₁
    modelC₀.comparison.iso modelC₁.comparison.iso modelC₀.comparison.smooth_to_native
    modelC₀.comparison.smooth_from_native modelC₁.comparison.smooth_to_native
    modelC₁.comparison.smooth_from_native
  exact exists_nativeCoefficientGreenKernel μ NC₀ NC₁ modelC₀.metric modelC₁.metric S₀ S₁
    H V J₀ J₁ G₀ Φ Ψ Pc.toLinearMap conjugate.choose conjugate.choose_spec.1
    conjugate.choose_spec.2 hH hJker hcommute hgreen i₀ i₁ i₂ hi₀ R hR P₀ P₁ G₁
    hP₀ hP₁ hG₁ e₀ e₁ he₀ he₁


private theorem HasGreenMetricKernelComparison.of_preparation
    {n m : ℕ} {Base Total Evaluation : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
    [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure Base) [IsSmoothPositiveMeasure (n := n) μ]
    (η : Measure Total) [IsSmoothPositiveMeasure (n := m) η]
    {S₀ S₁ : Base → Type*} {T₀ T₁ T₂ T₃ : Total → Type*}
    [∀ z, AddCommGroup (S₀ z)] [∀ z, Module ℂ (S₀ z)] [TopologicalSpace (TotalSpace Unit S₀)]
    [∀ z, AddCommGroup (S₁ z)] [∀ z, Module ℂ (S₁ z)] [TopologicalSpace (TotalSpace Unit S₁)]
    [∀ z, AddCommGroup (T₀ z)] [∀ z, Module ℂ (T₀ z)] [TopologicalSpace (TotalSpace Unit T₀)]
    [∀ z, AddCommGroup (T₁ z)] [∀ z, Module ℂ (T₁ z)] [TopologicalSpace (TotalSpace Unit T₁)]
    [∀ z, AddCommGroup (T₂ z)] [∀ z, Module ℂ (T₂ z)] [TopologicalSpace (TotalSpace Unit T₂)]
    [∀ z, AddCommGroup (T₃ z)] [∀ z, Module ℂ (T₃ z)] [TopologicalSpace (TotalSpace Unit T₃)]
    (A₀ : SmoothComplexBundleAtlas (n := m) T₀) (A₁ : SmoothComplexBundleAtlas (n := m) T₁)
    (A₂ : SmoothComplexBundleAtlas (n := m) T₂) (A₃ : SmoothComplexBundleAtlas (n := m) T₃)
    (C₀ : SmoothComplexBundleAtlas (n := n) S₀) (C₁ : SmoothComplexBundleAtlas (n := n) S₁)
    (H : A₀.smoothSections →ₗ[ℂ] A₁.smoothSections)
    (V : A₀.smoothSections →ₗ[ℂ] A₂.smoothSections)
    (V' : A₁.smoothSections →ₗ[ℂ] A₃.smoothSections)
    (Pc : AtlasPseudodifferentialOperator C₀ C₁ 1) (hPc : Pc.IsElliptic)
    (J₀ : A₀.smoothSections →ₗ[ℂ] A₀.smoothSections)
    (J₁ : A₁.smoothSections →ₗ[ℂ] A₁.smoothSections)
    (G₀ : A₂.smoothSections →ₗ[ℂ] A₀.smoothSections)
    (hJker : ∀ s, J₀ s ∈ V.ker) (hcommute : ∀ s, J₁ (H s) = H (J₀ s))
    (hgreen : ∀ s, G₀ (V s) = s - J₀ s)
    (paired₀ : ContinuousHermitianMetric T₀ → Prop) (paired₁ : ContinuousHermitianMetric T₁ → Prop)
    (gram₀ : ContinuousHermitianMetric S₀ → Prop) (gram₁ : ContinuousHermitianMetric S₁ → Prop)
    (evaluation : Evaluation → Prop)
    (sourceValues : Evaluation → (AtlasCoefficientKernelEquiv C₀ A₀ A₂ V) → Prop)
    (targetValues : Evaluation → (AtlasCoefficientKernelEquiv C₁ A₁ A₃ V') → Prop)
    (prepare₀ : ∀ (_Γ : AtlasBundlePresentation A₀) l, A₀.IsSmoothHermitianMetric l →
      HasNativeAtlasL2Estimate A₀ A₀ l l (fun i o ↦ HasLinearMapCompletionRealization i o J₀))
    (prepare₁ : ∀ (_Γ : AtlasBundlePresentation A₁) l, A₁.IsSmoothHermitianMetric l →
      HasNativeAtlasL2Estimate A₁ A₁ l l (fun i o ↦ HasLinearMapCompletionRealization i o J₁))
    (prepareGreen : ∀ (_Γ : AtlasBundlePresentation A₂) (_Γ' : AtlasBundlePresentation A₀)
        l, A₂.IsSmoothHermitianMetric l → ∀ l', A₀.IsSmoothHermitianMetric l' →
      HasNativeAtlasL2Estimate A₂ A₀ l l' (fun i o ↦ HasLinearMapCompletionRealization i o G₀))
    (evaluate₀ : ∀ ev Φ, evaluation ev → sourceValues ev Φ →
      ∀ l c, A₀.IsSmoothHermitianMetric l → paired₀ l → gram₀ c →
        HasNativeGreenEvaluation μ η C₀ A₀ c l (V.ker.subtype.comp Φ.toLinearMap))
    (evaluate₁ : ∀ ev Ψ, evaluation ev → targetValues ev Ψ →
      ∀ l c, A₁.IsSmoothHermitianMetric l → paired₁ l → gram₁ c →
        HasNativeGreenEvaluation μ η C₁ A₁ c l (V'.ker.subtype.comp Ψ.toLinearMap)) :
    HasGreenMetricKernelComparison μ η A₀ A₁ A₂ A₃ C₀ C₁ H V V' Pc.toLinearMap
      paired₀ paired₁ gram₀ gram₁
      (fun conclusion ↦ ∀ ev Φ Ψ, evaluation ev → sourceValues ev Φ → targetValues ev Ψ →
        (∀ u, H (Φ u).val = (Ψ (Pc.toLinearMap u)).val) → conclusion Φ Ψ) := by
  intro Γ₀ Γ₁ Γ₂ l₀ l₁ l₂ c₀ c₁ modelC₀ modelC₁ modelT₀ modelT₁ modelT₂
    hl₀ hl₁ hl₂ hpure₀ hpure₁ hgram₀ hgram₁ S₀ S₁ i₀ i₁ i₂ R hR
    ev Φ Ψ hev hΦ hΨ hH
  have projection₀ := (prepare₀ Γ₀ l₀ hl₀).specialize_operator η modelT₀ modelT₀ J₀
  have projection₁ := (prepare₁ Γ₁ l₁ hl₁).specialize_operator η modelT₁ modelT₁ J₁
  have greenExtension := (prepareGreen Γ₂ Γ₀ l₂ hl₂ l₀ hl₀).specialize_operator η modelT₂ modelT₀ G₀
  have evaluation₀ := HasNativeGreenEvaluation.specialize_models μ η C₀ A₀ c₀ l₀
    (V.ker.subtype.comp Φ.toLinearMap) modelC₀ modelT₀
    (evaluate₀ ev Φ hev hΦ l₀ c₀ hl₀ hpure₀ hgram₀)
  have evaluation₁ := HasNativeGreenEvaluation.specialize_models μ η C₁ A₁ c₁ l₁
    (V'.ker.subtype.comp Ψ.toLinearMap) modelC₁ modelT₁
    (evaluate₁ ev Ψ hev hΨ l₁ c₁ hl₁ hpure₁ hgram₁)
  have hi₀ : Function.Injective i₀ := (modelT₀.metric.smoothToL2_injective η).comp
    (SmoothAtlasNativeComparison.sectionEquiv A₀ modelT₀.bundle modelT₀.comparison).injective
  exact exists_nativeCoefficientGreenKernel_of_models μ C₀ C₁ c₀ c₁ modelC₀ modelC₁
    H V J₀ J₁ G₀ Φ (V'.ker.subtype.comp Ψ.toLinearMap) Pc hPc hH hJker hcommute hgreen
    i₀ i₁ i₂ hi₀ R hR projection₀.choose projection₁.choose greenExtension.choose
    projection₀.choose_spec projection₁.choose_spec greenExtension.choose_spec
    evaluation₀.choose evaluation₁.choose evaluation₀.choose_spec evaluation₁.choose_spec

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
  (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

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

/-- Native Green comparison with either a given common kernel evaluation or its existence. -/
def HasAssociatedGreenKernelRealizationInAtlasWithCompletion
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber) (complete : Bool) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1) (_hQ : Q.IsEquivariant IG σ σ' hA hA')
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker), Prop := by
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ e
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
  let H := C₀.horizontalLift S E A σ E' hA
  let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
  let V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' Q hQ
  let Pc := C₀.coefficientOperator S E E' ρ
  let gram (s t : Fin ρ.dimension → ℂ) :=
    ∫ y, k.pairing y ((e s).val.val y) ((e t).val.val y) ∂ν
  let comparison := HasGreenMetricKernelComparison (n := n) (m := n + r) (Base := B) (Total := Z)
    (S₀ := C) (S₁ := C') (T₀ := T) (T₁ := U) (T₂ := T') (T₃ := U')
    μ η AT AU AT' AU' AC AC' H V V' Pc.toLinearMap
    (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gram)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gram)
  exact if complete then
    comparison (fun conclusion ↦
      ∀ ev (Φ : AtlasCoefficientKernelEquiv AC AT AT' V)
        (Ψ : AtlasCoefficientKernelEquiv AC' AU AU' V'),
        IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val) ev →
        (∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val) →
        (∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val) →
        (∀ u, H (Φ u).val = (Ψ (Pc.toLinearMap u)).val) → conclusion Φ Ψ)
  else comparison (HasCoefficientKernelEvaluation
    (Evaluation := Hom ((πS : Z → B) *ᵖ K) D)
    (Source := AtlasCoefficientKernelEquiv AC AT AT' V)
    (Target := AtlasCoefficientKernelEquiv AC' AU AU' V')
    (IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val))
    (fun ev Φ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val)
    (fun ev Ψ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val))

/-- The exact Green-kernel comparison with the sphere atlases and evaluation basis fixed. -/
def HasAssociatedGreenKernelRealizationInAtlas
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas.{0, 0, 0} (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (Q : AtlasPseudodifferentialOperator A A' 1) (_hQ : Q.IsEquivariant IG σ σ' hA hA')
      (_e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker), Prop :=
  HasAssociatedGreenKernelRealizationInAtlasWithCompletion S E E' F F' σ σ' ρ μ ν hν C₀ h h' k false

/-- The native Green comparison in the supplied or constructed common evaluation mode. -/
def HasAssociatedGreenKernelRealizationWithCompletion
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') (complete : Bool) : Prop := by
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
  exact ∀ (e : (Fin ρ.dimension → ℂ) ≃ₗ[ℂ] Q.toLinearMap.ker),
    (∀ (g : G) (y : Y) (v : Fin ρ.dimension → ℂ),
      (e (ρ.representation g v)).val.val (g • y) =
        σ.linearMap g y ((e v).val.val y)) →
    HasAssociatedGreenKernelRealizationInAtlasWithCompletion S E E' F F' σ σ' ρ
      μ ν hν C₀ h h' k complete
      A A' hA hA' Q hQ e

/-- The native comparison with the exact associated Green kernel and closed range. -/
def HasAssociatedGreenKernelRealization
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ') : Prop :=
  HasAssociatedGreenKernelRealizationWithCompletion S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν C₀ h h' k Qn hQng false

/-- The three vertical operators have bounded native realizations in any prescribed models. -/
def HasAssociatedGreenVerticalPreparation :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (J : AtlasPseudodifferentialOperator A A 0)
      (_hJ : J.IsEquivariant IG σ σ hA hA)
      (Green : AtlasPseudodifferentialOperator A' A (-1))
      (_hGreen : Green.IsEquivariant IG σ' σ hA' hA), Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' J hJ Green hGreen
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
  let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A σ hA J hJ
  let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A σ hA J hJ
  let G₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Green hGreen
  exact
    (∀ (_Γ : AtlasBundlePresentation AT) (l : ContinuousHermitianMetric T),
      AT.IsSmoothHermitianMetric l →
      HasNativeAtlasL2Estimate AT AT l l (fun i o ↦ HasLinearMapCompletionRealization i o J₀)) ∧
    (∀ (_Γ : AtlasBundlePresentation AU) (l : ContinuousHermitianMetric U),
      AU.IsSmoothHermitianMetric l →
      HasNativeAtlasL2Estimate AU AU l l (fun i o ↦ HasLinearMapCompletionRealization i o J₁)) ∧
    (∀ (_Γ : AtlasBundlePresentation AT') (_Γ' : AtlasBundlePresentation AT)
        (l : ContinuousHermitianMetric T') (_hl : AT'.IsSmoothHermitianMetric l)
        (l' : ContinuousHermitianMetric T), AT.IsSmoothHermitianMetric l' →
      HasNativeAtlasL2Estimate AT' AT l l' (fun i o ↦ HasLinearMapCompletionRealization i o G₀))

omit [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
private theorem exists_associatedGreenVerticalPreparation
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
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
    ∀ (J : AtlasPseudodifferentialOperator A A 0)
      (_hJ : J.IsEquivariant IG σ σ hA hA)
      (Green : AtlasPseudodifferentialOperator A' A (-1))
      (_hGreen : Green.IsEquivariant IG σ' σ hA' hA),
      ∀ (Jzero : L₀.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
          L₀.toAtlasBundlePresentation.SobolevSpace 0),
        (∀ u, Jzero (L₀.toAtlasBundlePresentation.smoothToSobolev 0 u) =
          L₀.toAtlasBundlePresentation.smoothToSobolev 0 (J.toLinearMap u)) →
      ∀ (Rzero : L₁.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
          L₀.toAtlasBundlePresentation.SobolevSpace 0),
        (∀ u, Rzero (L₁.toAtlasBundlePresentation.smoothToSobolev 0 u) =
          L₀.toAtlasBundlePresentation.smoothToSobolev 0 (Green.toLinearMap u)) →
      HasAssociatedGreenVerticalPreparation (a := a) (a' := a')
        S E E' F F' σ σ' hσ hσ' J _hJ Green _hGreen := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' J hJ Green hGreen Jzero hJzero Rzero hRzero
  delta HasAssociatedGreenVerticalPreparation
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
  refine ⟨?_, ?_, ?_⟩
  · intro Γ l hl
    exact exists_associatedSphereTensorVertical_global_l2_realization
      (n := n) (r := r) (a := a) (m := 0)
      S E F F σ σ hσ hσ k k ν L₀ L₀ Jbase b hJbase J hJ Jzero hJzero Γ Γ l hl l hl
  · intro Γ l hl
    exact exists_associatedSphereTensorVertical_global_l2_realization
      (n := n) (r := r) (a := a') (m := 0)
      S E' F F σ σ hσ hσ k k ν L₀ L₀ Jbase' b' hJbase' J hJ Jzero hJzero Γ Γ l hl l hl
  · exact exists_associatedSphereTensorVertical_global_l2_realization
      (n := n) (r := r) (a := a) (m := -1)
      S E F' F σ' σ hσ' hσ k' k ν L₁ L₀ Jbase b hJbase Green hGreen Rzero hRzero

private theorem associated_greenKernelRealization_complete
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hC : C₀.baseOperator.IsElliptic)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1) (hQn : Qn.IsElliptic)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (L₀ : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L₁ : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (Jbase : SmoothBundlePresentation (n := n) (r := a) E)
    (Jbase' : SmoothBundlePresentation (n := n) (r := a') E')
    (b : Fin Jbase.size → B) (b' : Fin Jbase'.size → B)
    (hJbase : ∀ j, tsupport (Jbase.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (hJbase' : ∀ j, tsupport (Jbase'.cutoff j) ⊆ (S.trivialization (b' j)).baseSet)
    (hGreenData : HasEquivariantGreenAtlasData IG F F' σ σ' hσ hσ' k ν Qn L₀ L₁ hQn) :
    HasAssociatedGreenKernelRealizationWithCompletion S E E' F F' σ σ' hσ hσ' ρ
      μ ν hν C₀ h h' k Qn hQng true := by
  delta HasAssociatedGreenKernelRealizationWithCompletion
  classical
  delta HasEquivariantGreenAtlasData at hGreenData
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ e he
  let f := Q.toLinearMap.ker.subtype.comp e.toLinearMap
  have evaluationBase₀ := exists_associatedTensorKernelEvaluation_l2_isometry
    (n := n) (r := r) (a := a) S E A σ hA ρ h k.toContinuousHermitianMetric
    k.isSmoothHermitianMetric_nativeAtlas μ ν hν f
  have evaluationBase₁ := exists_associatedTensorKernelEvaluation_l2_isometry
    (n := n) (r := r) (a := a') S E' A σ hA ρ h' k.toContinuousHermitianMetric
    k.isSmoothHermitianMetric_nativeAtlas μ ν hν f
  delta HasAssociatedGreenKernelRealizationInAtlasWithCompletion
  let greenData := Classical.choice hGreenData
  let Green := greenData.val.1
  let J := greenData.val.2
  have hGreen := greenData.property.1
  have hJ := greenData.property.2.1
  have hQJ := greenData.property.2.2.2.1
  have hGQ := greenData.property.2.2.2.2.1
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  intro AT AT' AU AU' AC AC' H V V' Pc gram
  have hPc := C₀.coefficientOperator_isElliptic (a := a) (a' := a') S E E' ρ hC
  let J₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A σ hA J hJ
  let J₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A σ hA J hJ
  let G₀ := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA Green hGreen
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  have hJker := associatedSphereTensorVerticalOperator_mem_ker (a := a)
    S E A σ hA A' σ' hA' Q J hQ hJ hQJ
  have hcommute := LinearMap.congr_fun
    (C₀.horizontalLift_vertical_commute S E A σ hA A σ hA E' J hJ)
  have hgreen := LinearMap.congr_fun
    (associatedSphereTensorVerticalOperator_comp_eq_id_sub (a := a)
      S E A σ hA A' σ' hA' Q Green J hQ hGreen hJ hGQ)
  have sobolev := greenData.property.2.2.2.2.2
  let Rzero := sobolev.choose
  let Jzero := sobolev.choose_spec.2.choose
  have hRzero := sobolev.choose_spec.1
  have hJzero := sobolev.choose_spec.2.choose_spec
  have preparation := exists_associatedGreenVerticalPreparation (a := a) (a' := a')
    S E E' F F' σ σ' hσ hσ'
    ν k k' L₀ L₁ Jbase Jbase' b b' hJbase hJbase' J hJ Green hGreen Jzero hJzero Rzero hRzero
  simp only [ite_true]
  refine HasGreenMetricKernelComparison.of_preparation μ η AT AU AT' AU' AC AC' H V V'
    Pc hPc J₀ J₁ G₀ hJker hcommute hgreen
    (IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore)
    (IsAssociatedSphereTensorPairing S E' σ h'.toCore k.toCore)
    (IsAssociatedKernelGramPairing S E ρ h.pairing gram)
    (IsAssociatedKernelGramPairing S E' ρ h'.pairing gram)
    (IsAssociatedKernelEvaluation S σ ρ (fun v ↦ (e v).val.val))
    (fun ev Φ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E σ ρ ev u.val (Φ u).val.val)
    (fun ev Ψ ↦ ∀ u, IsAssociatedTensorEvaluationSection S E' σ ρ ev u.val (Ψ u).val.val)
    preparation.1 preparation.2.1 preparation.2.2 ?_ ?_
  · intro ev Φ hev hΦ l c hl hpure hgram
    exact evaluationBase₀ ev hev l c hl hpure hgram (V.ker.subtype.comp Φ.toLinearMap) hΦ
  · intro ev Ψ hev hΨ l c hl hpure hgram
    exact evaluationBase₁ ev hev l c hl hpure hgram (V'.ker.subtype.comp Ψ.toLinearMap) hΨ

private theorem associated_greenKernelRealization_of_completion
    (μ : Measure B) [IsFiniteMeasure μ] [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (Qn : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν 1)
    (hQng : Qn.IsEquivariant IG σ σ' hσ hσ')
    (completion : HasAssociatedGreenKernelRealizationWithCompletion S E E' F F'
      σ σ' hσ hσ' ρ μ ν hν C₀ h h' k Qn hQng true) :
    HasAssociatedGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ h h' k Qn hQng := by
  delta HasAssociatedGreenKernelRealization HasAssociatedGreenKernelRealizationWithCompletion
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ e he
  delta HasAssociatedGreenKernelRealizationInAtlasWithCompletion
  have hkernelData : HasHorizontalLiftCoefficientKernelRealization
      S E E' A σ hA A' σ' hA' ρ C₀ Q hQ e :=
    C₀.exists_horizontalLift_coefficientKernelRealization S E E' A σ hA A' σ' hA' ρ Q hQ e he
  delta HasHorizontalLiftCoefficientKernelRealization at hkernelData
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
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro η
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  intro AT AT' AU AU' AC AC' H V V' Pc gram
  let ev := hkernelData.choose
  have hev := hkernelData.choose_spec.1
  let evaluations := hkernelData.choose_spec.2
  let Φ := evaluations.choose
  let Ψ := evaluations.choose_spec.choose
  have hΦ := evaluations.choose_spec.choose_spec.1
  have hΨ := evaluations.choose_spec.choose_spec.2.1
  have hH := evaluations.choose_spec.choose_spec.2.2
  have complete := completion e he
  simp only [Bool.false_eq_true, ite_false]
  delta HasGreenMetricKernelComparison
  intro Γ₀ Γ₁ Γ₂ l₀ l₁ l₂ c₀ c₁ modelC₀ modelC₁ modelT₀ modelT₁ modelT₂
    hl₀ hl₁ hl₂ hpure₀ hpure₁ hgram₀ hgram₁ S₀ S₁ i₀ i₁ i₂
  delta HasGreenKernelOfJointGraph
  intro R hR
  refine ⟨ev, hev, Φ, Ψ, hΦ, hΨ, ?_⟩
  exact complete Γ₀ Γ₁ Γ₂ l₀ l₁ l₂ c₀ c₁ modelC₀ modelC₁ modelT₀ modelT₁ modelT₂
    hl₀ hl₁ hl₂ hpure₀ hpure₁ hgram₀ hgram₁ R hR ev Φ Ψ hev hΦ hΨ hH


/-- Original elliptic data construct the associated closed-kernel and closed-range comparison. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_greenKernelRealization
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
    HasAssociatedGreenKernelRealization S E E' F F' σ σ' hσ hσ' ρ μ ν hν C₀ h h' k Qn hQng := by
  have hGreenData := Qn.exists_equivariantGreenAtlasData IG F F' σ σ' hσ hσ' k k'
    hk hk' ν hν hQng L₀ L₁ hQn
  have completion := associated_greenKernelRealization_complete S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν C₀ hC h h' k k' Qn hQn hQng L₀ L₁ Jbase Jbase' b b' hJbase hJbase' hGreenData
  exact associated_greenKernelRealization_of_completion S E E' F F' σ σ' hσ hσ' ρ
    μ ν hν C₀ h h' k Qn hQng completion

end AtiyahSinger
