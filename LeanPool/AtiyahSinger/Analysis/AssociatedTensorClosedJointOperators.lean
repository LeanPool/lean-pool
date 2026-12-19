/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalAdjoint
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorJointL2Realization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorNativeVerticalAdjoint
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasCovariantSobolev
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereTensorMetric

/-!
# Closed joint operators for the associated tensor square

Public module ID: M0140.

Four tensor metrics and compatible native models are chosen once. The full
native sphere operator and its metric formal adjoint give the two vertical
adjunctions. The principal localization supplies the two complete horizontal
adjoints. These certificates produce two dense closed joint graphs in the same
four integral Hilbert spaces, with the cross pairing inherited from the
commuting square.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- A native model with the specified rank and atlas metric. -/
structure NativeAtlasMetricModel {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (l : ContinuousHermitianMetric E) (rank : ℕ) where
  /-- The smooth native bundle. -/
  bundle : SmoothFiniteComplexBundle (n := m) M
  /-- The rank of the native bundle. -/
  rank_eq : bundle.rank = rank
  /-- The smooth comparison in both directions. -/
  comparison : SmoothAtlasNativeComparison A bundle
  /-- The native smooth Hermitian metric. -/
  metric : SmoothHermitianMetric (n := m) (r := bundle.rank) bundle.Fiber
  /-- The comparison identifies the original and native pairings. -/
  pairing_eq : IsAtlasNativeMetricTransport l bundle comparison.iso metric

private theorem exists_nativeAtlasMetricModel {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [CompactSpace M] [T2Space M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (l : ContinuousHermitianMetric E) (hl : A.IsSmoothHermitianMetric l) (rank : ℕ)
    (hrank : ∀ z, Module.finrank ℂ (E z) = rank) : Nonempty (NativeAtlasMetricModel A l rank) := by
  obtain ⟨N, hN, e, he, hi⟩ := A.exists_native_model_with_atlasMaps rank hrank
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  obtain ⟨metric, hmetric⟩ := A.exists_native_smoothHermitianMetric l hl N e hi
  exact ⟨⟨N, hN, ⟨e, he, hi⟩, metric, hmetric⟩⟩

private theorem exists_nativeAtlasMetricModel_of_pairing {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [T2Space M]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    {pairing : ContinuousHermitianMetric E → Prop} {rank : ℕ}
    (hrank : ∀ z, Module.finrank ℂ (E z) = rank)
    (hmetric : ∃ l, A.IsSmoothHermitianMetric l ∧ pairing l) :
    ∃ l, A.IsSmoothHermitianMetric l ∧ pairing l ∧ Nonempty (NativeAtlasMetricModel A l rank) := by
  obtain ⟨l, hl, hpure⟩ := hmetric
  exact ⟨l, hl, hpure, exists_nativeAtlasMetricModel A l hl rank hrank⟩

/-- The original integral adjoints and closed joint graphs in the given native models. -/
def HasNativeTensorAdjointGraphs {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (H₁' : Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) : Prop :=
  let N₀₀ := native₀₀.bundle
  let N₁₀ := native₁₀.bundle
  let N₀₁ := native₀₁.bundle
  let N₁₁ := native₁₁.bundle
  let k₀₀ := native₀₀.metric
  let k₁₀ := native₁₀.metric
  let k₀₁ := native₀₁.metric
  let k₁₁ := native₁₁.metric
  let e₀₀ := native₀₀.comparison
  let e₁₀ := native₁₀.comparison
  let e₀₁ := native₀₁.comparison
  let e₁₁ := native₁₁.comparison
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  ∃ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
  H₀a = ∑ j, H₀' j ∧ H₁a = ∑ j, H₁' j ∧
  let p₀₀ := atlasSectionPairing A₀₀ l₀₀
  let p₁₀ := atlasSectionPairing A₁₀ l₁₀
  let p₀₁ := atlasSectionPairing A₀₁ l₀₁
  let p₁₁ := atlasSectionPairing A₁₁ l₁₁
  IsIntegralSectionAdjoint η p₀₀ p₁₀ H₀ H₀a ∧
  IsIntegralSectionAdjoint η p₀₁ p₁₁ H₁ H₁a ∧
  IsIntegralSectionAdjoint η p₀₀ p₀₁ V₀ V₀a ∧
  IsIntegralSectionAdjoint η p₁₀ p₁₁ V₁ V₁a ∧
  let S₀₀ := (atlasSmoothSectionEquiv A₀₀ (nativeSmoothComplexBundleAtlas N₀₀.Fiber)
    e₀₀.iso e₀₀.smooth_to_native e₀₀.smooth_from_native).trans
    (nativeSmoothSectionLinearEquiv N₀₀.Fiber)
  let i₀₀ := (k₀₀.smoothToL2 η).comp S₀₀.toLinearMap
  let S₁₀ := (atlasSmoothSectionEquiv A₁₀ (nativeSmoothComplexBundleAtlas N₁₀.Fiber)
    e₁₀.iso e₁₀.smooth_to_native e₁₀.smooth_from_native).trans
    (nativeSmoothSectionLinearEquiv N₁₀.Fiber)
  let i₁₀ := (k₁₀.smoothToL2 η).comp S₁₀.toLinearMap
  let S₀₁ := (atlasSmoothSectionEquiv A₀₁ (nativeSmoothComplexBundleAtlas N₀₁.Fiber)
    e₀₁.iso e₀₁.smooth_to_native e₀₁.smooth_from_native).trans
    (nativeSmoothSectionLinearEquiv N₀₁.Fiber)
  let i₀₁ := (k₀₁.smoothToL2 η).comp S₀₁.toLinearMap
  let S₁₁ := (atlasSmoothSectionEquiv A₁₁ (nativeSmoothComplexBundleAtlas N₁₁.Fiber)
    e₁₁.iso e₁₁.smooth_to_native e₁₁.smooth_from_native).trans
    (nativeSmoothSectionLinearEquiv N₁₁.Fiber)
  let i₁₁ := (k₁₁.smoothToL2 η).comp S₁₁.toLinearMap
  HasClosedJointGraphsWithCrossPairing
    (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.topologicalClosure
    (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.topologicalClosure

private theorem HasNativeTensorAdjointGraphs.of_realizations
    {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (closedGraphs : HasNativeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a)
    (hH₀ : IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀)
      (atlasSectionPairing A₁₀ l₁₀) H₀
      ((∑ j, H₀' j : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)))
    (hH₁ : IsIntegralSectionAdjoint η (atlasSectionPairing A₀₁ l₀₁)
      (atlasSectionPairing A₁₁ l₁₁) H₁
      ((∑ j, H₁' j : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)))
    (hV₀ : IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀)
      (atlasSectionPairing A₀₁ l₀₁) V₀ V₀a)
    (hV₁ : IsIntegralSectionAdjoint η (atlasSectionPairing A₁₀ l₁₀)
      (atlasSectionPairing A₁₁ l₁₁) V₁ V₁a) :
    HasNativeTensorAdjointGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' := by
  classical
  let H₀a := ∑ j, H₀' j
  let H₁a := ∑ j, H₁' j
  refine ⟨H₀a, H₁a, rfl, rfl, hH₀, hH₁, hV₀, hV₁, ?_⟩
  let N₀₀ := native₀₀.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let N₁₀ := native₁₀.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let N₀₁ := native₀₁.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let N₁₁ := native₁₁.bundle
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  exact closedGraphs
    l₀₀ l₁₀ l₀₁ l₁₁ N₀₀ N₁₀ N₀₁ N₁₁
    native₀₀.metric native₁₀.metric native₀₁.metric native₁₁.metric
    native₀₀.comparison.iso native₁₀.comparison.iso
    native₀₁.comparison.iso native₁₁.comparison.iso
    native₀₀.comparison.smooth_to_native native₀₀.comparison.smooth_from_native
    native₁₀.comparison.smooth_to_native native₁₀.comparison.smooth_from_native
    native₀₁.comparison.smooth_to_native native₀₁.comparison.smooth_from_native
    native₁₁.comparison.smooth_to_native native₁₁.comparison.smooth_from_native
    native₀₀.pairing_eq native₁₀.pairing_eq native₀₁.pairing_eq native₁₁.pairing_eq
    H₀a H₁a hH₀ hH₁ hV₀ hV₁

/-- Equations for the same family of local adjoints, with smooth supported cutoffs. -/
def HasLocalAdjointWitness {Cutoff Adjoints : Type*}
    (smooth supported plateau : Cutoff → Prop)
    (coordinates : ∀ β, smooth β → supported β → Adjoints → Prop)
    (conclusion : Adjoints → Prop) : Prop :=
  ∃ (β : Cutoff) (hsmooth : smooth β) (hsupport : supported β), plateau β ∧
    ∃ adjoints : Adjoints, coordinates β hsmooth hsupport adjoints ∧ conclusion adjoints

/-- Transfer the conclusion while preserving every local adjoint witness. -/
theorem HasLocalAdjointWitness.map_conclusion {Cutoff Adjoints : Type*}
    {smooth supported plateau : Cutoff → Prop}
    {coordinates : ∀ β, smooth β → supported β → Adjoints → Prop}
    {before after : Adjoints → Prop}
    (h : HasLocalAdjointWitness smooth supported plateau coordinates before)
    (transfer : ∀ a, before a → after a) :
    HasLocalAdjointWitness smooth supported plateau coordinates after := by
  obtain ⟨β, hβ, hsβ, hpβ, A, hA, hBefore⟩ := h
  exact ⟨β, hβ, hsβ, hpβ, A, hA, transfer A hBefore⟩

/-- Four metric models and the two local adjoint families realize the joint graphs. -/
def HasNativeJointGraphComparison {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (localAdjoints₁ : ((Index → A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections) → Prop) → Prop) :
    Prop :=
  ∃ l₀₀ l₁₀ l₀₁ l₁₁,
    A₀₀.IsSmoothHermitianMetric l₀₀ ∧ A₁₀.IsSmoothHermitianMetric l₁₀ ∧
    A₀₁.IsSmoothHermitianMetric l₀₁ ∧ A₁₁.IsSmoothHermitianMetric l₁₁ ∧
    p₀₀ l₀₀ ∧ p₁₀ l₁₀ ∧ p₀₁ l₀₁ ∧ p₁₁ l₁₁ ∧
    ∃ (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
      (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
      (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
      (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
      localAdjoints₀ fun H₀' ↦ localAdjoints₁ fun H₁' ↦
        HasNativeTensorAdjointGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
          native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'

private theorem HasNativeJointGraphComparison.of_data {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (map₀ : ∀ {P Q}, localAdjoints₀ P → (∀ a, P a → Q a) → localAdjoints₀ Q)
    (map₁ : ∀ {P Q}, localAdjoints₁ P → (∀ a, P a → Q a) → localAdjoints₁ Q)
    (metric₀₀ : ∃ l, A₀₀.IsSmoothHermitianMetric l ∧ p₀₀ l ∧
      Nonempty (NativeAtlasMetricModel A₀₀ l rank₀₀))
    (metric₁₀ : ∃ l, A₁₀.IsSmoothHermitianMetric l ∧ p₁₀ l ∧
      Nonempty (NativeAtlasMetricModel A₁₀ l rank₁₀))
    (metric₀₁ : ∃ l, A₀₁.IsSmoothHermitianMetric l ∧ p₀₁ l ∧
      Nonempty (NativeAtlasMetricModel A₀₁ l rank₀₁))
    (metric₁₁ : ∃ l, A₁₁.IsSmoothHermitianMetric l ∧ p₁₁ l ∧
      Nonempty (NativeAtlasMetricModel A₁₁ l rank₁₁))
    (horizontal₀ : ∀ l l', A₀₀.IsSmoothHermitianMetric l → A₁₀.IsSmoothHermitianMetric l' →
      p₀₀ l → p₁₀ l' → localAdjoints₀
        (fun adjoints ↦ IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l)
          (atlasSectionPairing A₁₀ l') H₀
          (∑ j, adjoints j : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)))
    (horizontal₁ : ∀ l l', A₀₁.IsSmoothHermitianMetric l → A₁₁.IsSmoothHermitianMetric l' →
      p₀₁ l → p₁₁ l' → localAdjoints₁
        (fun adjoints ↦ IsIntegralSectionAdjoint η (atlasSectionPairing A₀₁ l)
          (atlasSectionPairing A₁₁ l') H₁
          (∑ j, adjoints j : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections)))
    (vertical₀ : ∀ l l', A₀₀.IsSmoothHermitianMetric l → A₀₁.IsSmoothHermitianMetric l' →
      p₀₀ l → p₀₁ l' → IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l)
        (atlasSectionPairing A₀₁ l') V₀ V₀a)
    (vertical₁ : ∀ l l', A₁₀.IsSmoothHermitianMetric l → A₁₁.IsSmoothHermitianMetric l' →
      p₁₀ l → p₁₁ l' → IsIntegralSectionAdjoint η (atlasSectionPairing A₁₀ l)
        (atlasSectionPairing A₁₁ l') V₁ V₁a)
    (closedGraphs : HasNativeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a) :
    HasNativeJointGraphComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a
      localAdjoints₀ localAdjoints₁ := by
  obtain ⟨l₀₀, hl₀₀, hp₀₀, ⟨native₀₀⟩⟩ := metric₀₀
  obtain ⟨l₁₀, hl₁₀, hp₁₀, ⟨native₁₀⟩⟩ := metric₁₀
  obtain ⟨l₀₁, hl₀₁, hp₀₁, ⟨native₀₁⟩⟩ := metric₀₁
  obtain ⟨l₁₁, hl₁₁, hp₁₁, ⟨native₁₁⟩⟩ := metric₁₁
  refine ⟨l₀₀, l₁₀, l₀₁, l₁₁, hl₀₀, hl₁₀, hl₀₁, hl₁₁, hp₀₀, hp₁₀, hp₀₁, hp₁₁,
    native₀₀, native₁₀, native₀₁, native₁₁, ?_⟩
  apply map₀ (horizontal₀ l₀₀ l₁₀ hl₀₀ hl₁₀ hp₀₀ hp₁₀)
  intro H₀' hH₀
  apply map₁ (horizontal₁ l₀₁ l₁₁ hl₀₁ hl₁₁ hp₀₁ hp₁₁)
  intro H₁' hH₁
  exact HasNativeTensorAdjointGraphs.of_realizations η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'
    closedGraphs hH₀ hH₁ (vertical₀ l₀₀ l₀₁ hl₀₀ hl₀₁ hp₀₀ hp₀₁)
    (vertical₁ l₁₀ l₁₁ hl₁₀ hl₁₁ hp₁₀ hp₁₁)

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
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
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection (F := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

/-- The pairing of the two specified factor metrics in native tensor coordinates. -/
def HasNativeAssociatedTensorPairing
    (h : SmoothHermitianMetric (n := n) (r := a) E) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    ContinuousHermitianMetric T → Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  exact IsAssociatedSphereTensorPairing S E σ h.toCore k.toCore

omit [IsManifold (𝓡 n) ∞ B] [IsSmoothComplexBundle (n := n) (r := a) E] in
private theorem associatedSphereTensorFiber_finrank :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∀ z : Z, Module.finrank ℂ (T z) = a * F.rank := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro _ z
  obtain ⟨⟨p, y⟩, rfl⟩ := Quotient.exists_rep z
  change Module.finrank ℂ (T (associatedBundleMk G P Y p y)) = a * F.rank
  rw [← (associatedSphereTensorFiberEquiv S E σ p y).finrank_eq,
    Module.finrank_tensorProduct,
    VectorBundle.finrank_eq ℂ (EuclideanSpace ℂ (Fin a)) E (projection p),
    VectorBundle.finrank_eq ℂ (EuclideanSpace ℂ (Fin F.rank)) F.Fiber y]
  simp

/-- A native metric model with the prescribed tensor metric and rank. -/
def HasNativeAssociatedTensorMetric
    (h : SmoothHermitianMetric (n := n) (r := a) E) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    ∃ l, AT.IsSmoothHermitianMetric l ∧
      HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F) (σ := σ) (k := k) h l ∧
      Nonempty (NativeAtlasMetricModel AT l (a * F.rank))

include hk in
private theorem exists_nativeAssociatedTensorMetric
    [MeasurableSpace B] [T2Space B] [SecondCountableTopology B]
    [T2Space Z] [CompactSpace Z]
    (h : SmoothHermitianMetric (n := n) (r := a) E) :
    HasNativeAssociatedTensorMetric S E F σ hσ k h := by
  delta HasNativeAssociatedTensorMetric
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro A hA
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  intro AT
  have hrank := associatedSphereTensorFiber_finrank (a := a) S E F σ
  have metric := exists_associatedSphereTensorMetric (a := a)
    S E A σ hA h.toContinuousHermitianMetric
    h.isSmoothHermitianMetric_nativeAtlas k.toContinuousHermitianMetric
    k.isSmoothHermitianMetric_nativeAtlas hk
  exact exists_nativeAtlasMetricModel_of_pairing AT hrank metric

variable [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  {a' : ℕ} [T2Space B] [SecondCountableTopology B]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ] [IsFiniteMeasure μ]

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z

private def HasNativeHorizontalIntegralAdjoint
    {m : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
    let AU := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
    ∀ (l : ContinuousHermitianMetric T) (l' : ContinuousHermitianMetric U),
      AT.IsSmoothHermitianMetric l → AU.IsSmoothHermitianMetric l' →
      HasNativeAssociatedTensorPairing (S := S) (E := E) (F := F) (σ := σ) (k := k) h l →
      HasNativeAssociatedTensorPairing (S := S) (E := E') (F := F) (σ := σ) (k := k) h' l' →
      HasLocalAdjointWitness
        (fun β : Fin C₀.size → B → ℝ ↦ ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (β j))
        (fun β ↦ ∀ j, tsupport (β j) ⊆ (S.trivialization (C₀.center j)).baseSet)
        (fun β ↦ ∀ j, ∀ x ∈ (C₀.piece j).chart.symm ''
          (tsupport (C₀.piece j).input.cutoff ∪ tsupport (C₀.piece j).output.cutoff), β j x = 1)
        (HasHorizontalAdjointCoordinates (a := a) (a' := a') S E A σ E' C₀ h h' hA)
        (fun H' ↦
          let adjoint : AU.smoothSections →ₗ[ℂ] AT.smoothSections := ∑ j, H' j
          IsIntegralSectionAdjoint (associatedProductMeasure S.toIsPrincipalBundle μ ν hν)
            (atlasSectionPairing AT l) (atlasSectionPairing AU l')
            (C₀.horizontalLift S E A σ E' hA) adjoint)

private theorem PrincipalPseudodifferentialLocalization.exists_nativeHorizontalIntegralAdjoint
    {m : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    HasNativeHorizontalIntegralAdjoint (a := a) (a' := a') S E F σ hσ k E' C₀ h h' ν hν := by
  delta HasNativeHorizontalIntegralAdjoint
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro A hA AT AU l l' hl hl' hp hp'
  have data := C₀.exists_horizontalLift_integral_adjoint S E A σ E' h h' hA ν hν k.toCore
  let β := data.choose
  let H' := data.choose_spec.2.2.2.choose
  have hcoordinates := data.choose_spec.2.2.2.choose_spec.1
  have hAdjoint := data.choose_spec.2.2.2.choose_spec.2 l l' hl hl' hp hp'
  exact ⟨β, data.choose_spec.1, data.choose_spec.2.1, data.choose_spec.2.2.1, H',
    hcoordinates, hAdjoint⟩

/-- The original four metric models for specified equivariant forward and adjoint atlas maps. -/
def HasAssociatedClosedJointOperatorsAtlas
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν) :
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∀ (A : SmoothComplexBundleAtlas (n := r) F.Fiber)
      (A' : SmoothComplexBundleAtlas (n := r) F'.Fiber)
      (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (QA : AtlasPseudodifferentialOperator A A' d)
      (JA : AtlasPseudodifferentialOperator A' A d),
      QA.IsEquivariant IG σ σ' hA hA' → JA.IsEquivariant IG σ' σ hA' hA → Prop := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA
  let Kbase (j : Fin C₀.size) := (C₀.piece j).chart.symm ''
    (tsupport (C₀.piece j).input.cutoff ∪ tsupport (C₀.piece j).output.cutoff)
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  let A₀₀ := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
  let A₁₀ := associatedSphereTensorBundleAtlas (a := a') S E' A σ hA
  let A₀₁ := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
  let A₁₁ := associatedSphereTensorBundleAtlas (a := a') S E' A' σ' hA'
  let localAdjoints {Adjoints : Type _} := HasLocalAdjointWitness (Adjoints := Adjoints)
    (fun β : Fin C₀.size → B → ℝ ↦ ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (β j))
    (fun β ↦ ∀ j, tsupport (β j) ⊆ (S.trivialization (C₀.center j)).baseSet)
    (fun β ↦ ∀ j, ∀ x ∈ Kbase j, β j x = 1)
  let localAdjoints₀ := localAdjoints
    (HasHorizontalAdjointCoordinates (a := a) (a' := a') S E A σ E' C₀ h h' hA)
  let localAdjoints₁ := localAdjoints
    (HasHorizontalAdjointCoordinates (a := a) (a' := a') S E A' σ' E' C₀ h h' hA')
  let H₀ := C₀.horizontalLift S E A σ E' hA
  let H₁ := C₀.horizontalLift S E A' σ' E' hA'
  let V₀ := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' QA hQA
  let V₁ := associatedSphereTensorVerticalOperator (a := a') S E' A σ hA A' σ' hA' QA hQA
  let V₀a := associatedSphereTensorVerticalOperator (a := a) S E A' σ' hA' A σ hA JA hJA
  let V₁a := associatedSphereTensorVerticalOperator (a := a') S E' A' σ' hA' A σ hA JA hJA
  exact HasNativeJointGraphComparison (m := n + r) (M := Z) (Index := Fin C₀.size)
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

/-- Given equivariance of both sphere maps, the original associated joint operators. -/
def HasAssociatedClosedJointOperatorsOfAtlasEquivariance
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d) :=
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
    fun (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA) ↦
      HasAssociatedClosedJointOperatorsAtlas (S := S) (E := E) (E' := E') (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') C₀ h h' ν hν A A' hA hA' QA JA hQA hJA

/-- The original joint adjoints and closed graphs in the same four native models. -/
def HasAssociatedClosedJointOperators
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    let QA := Q.toAtlasPseudodifferentialOperator
    let JA := (Q.metricFormalAdjoint k k').toAtlasPseudodifferentialOperator
    ∃ (hQA : QA.IsEquivariant IG σ σ' hA hA')
      (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedClosedJointOperatorsOfAtlasEquivariance S E F F' σ σ' hσ hσ' k k' E'
        C₀ h h' ν hν Q hQA hJA

private def HasClosedJointAtlasCertificates
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    : Prop :=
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
    ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA') (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedSphereTensorVerticalAdjunctionAtAtlas (a := a) S E F F' σ σ' k k' μ ν hν
        h.toCore A A' hA hA' QA JA hQA hJA →
      HasAssociatedSphereTensorVerticalAdjunctionAtAtlas (a := a') S E' F F' σ σ' k k' μ ν hν
        h'.toCore A A' hA hA' QA JA hQA hJA →
      AssociatedSphereHorizontalVerticalJointRealizationSpec
        S E A σ hA A' σ' hA' E' C₀ QA JA hQA hJA ν hν →
      HasAssociatedClosedJointOperatorsAtlas S E F F' σ σ' k k' E'
        C₀ h h' ν hν A A' hA hA' QA JA hQA hJA

private theorem exists_associated_closedJointOperators_in_atlas
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (metric₀₀ : HasNativeAssociatedTensorMetric S E F σ hσ k h)
    (metric₁₀ : HasNativeAssociatedTensorMetric S E' F σ hσ k h')
    (metric₀₁ : HasNativeAssociatedTensorMetric S E F' σ' hσ' k' h)
    (metric₁₁ : HasNativeAssociatedTensorMetric S E' F' σ' hσ' k' h')
    (horizontal₀ : HasNativeHorizontalIntegralAdjoint (a := a) (a' := a')
      S E F σ hσ k E' C₀ h h' ν hν)
    (horizontal₁ : HasNativeHorizontalIntegralAdjoint (a := a) (a' := a')
      S E F' σ' hσ' k' E' C₀ h h' ν hν) :
    HasClosedJointAtlasCertificates S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q := by
  delta HasClosedJointAtlasCertificates
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA hV₀ hV₁ closedGraphs
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let lm := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm
  let := linearModelChartedSpace lm Z
  let := isManifold_linearModelChartedSpace lm Z
  let η := associatedProductMeasure S.toIsPrincipalBundle μ ν hν
  let : IsSmoothPositiveMeasure (n := n + r) η :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  delta HasAssociatedClosedJointOperatorsAtlas
  apply HasNativeJointGraphComparison.of_data (m := n + r) (M := Z) (Index := Fin C₀.size)
    (η := η)
  · exact fun h transfer ↦ HasLocalAdjointWitness.map_conclusion h transfer
  · exact fun h transfer ↦ HasLocalAdjointWitness.map_conclusion h transfer
  · exact metric₀₀
  · exact metric₁₀
  · exact metric₀₁
  · exact metric₁₁
  · exact horizontal₀
  · exact horizontal₁
  · intro l l' hl hl' hp hp' u v
    exact hV₀ l l' hl hl' hp hp' u v
  · intro l l' hl hl' hp hp' u v
    exact hV₁ l l' hl hl' hp hp' u v
  · exact closedGraphs


private theorem exists_associated_closedJointOperators_of_certificates
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (metric₀₀ : HasNativeAssociatedTensorMetric S E F σ hσ k h)
    (metric₁₀ : HasNativeAssociatedTensorMetric S E' F σ hσ k h')
    (metric₀₁ : HasNativeAssociatedTensorMetric S E F' σ' hσ' k' h)
    (metric₁₁ : HasNativeAssociatedTensorMetric S E' F' σ' hσ' k' h')
    (hvertical₀ : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ'
      hσ hσ' k k' μ ν hν Q h.toCore)
    (hvertical₁ : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ'
      hσ hσ' k k' μ ν hν Q h'.toCore)
    (horizontal₀ : HasNativeHorizontalIntegralAdjoint (a := a) (a' := a')
      S E F σ hσ k E' C₀ h h' ν hν)
    (horizontal₁ : HasNativeHorizontalIntegralAdjoint (a := a) (a' := a')
      S E F' σ' hσ' k' E' C₀ h h' ν hν)
    (closedData :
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
      ∀ (hQA : QA.IsEquivariant IG σ σ' hA hA')
        (hJA : JA.IsEquivariant IG σ' σ hA' hA),
        AssociatedSphereHorizontalVerticalJointRealizationSpec
          S E A σ hA A' σ' hA' E' C₀ QA JA hQA hJA ν hν) :
    HasAssociatedClosedJointOperators S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q := by
  have atlas := exists_associated_closedJointOperators_in_atlas S E F F' σ σ' hσ hσ' k k' E'
    C₀ h h' ν hν Q metric₀₀ metric₁₀ metric₀₁ metric₁₁ horizontal₀ horizontal₁
  obtain ⟨hQA, hJA, hV₀⟩ := hvertical₀
  obtain ⟨_, _, hV₁⟩ := hvertical₁
  exact ⟨hQA, hJA, atlas hQA hJA hV₀ hV₁ (closedData hQA hJA)⟩


private theorem exists_associated_closedJointOperators_of_data
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (metric₀₀ : HasNativeAssociatedTensorMetric S E F σ hσ k h)
    (metric₁₀ : HasNativeAssociatedTensorMetric S E' F σ hσ k h')
    (metric₀₁ : HasNativeAssociatedTensorMetric S E F' σ' hσ' k' h)
    (metric₁₁ : HasNativeAssociatedTensorMetric S E' F' σ' hσ' k' h')
    (hvertical₀ : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a) S E F F' σ σ'
      hσ hσ' k k' μ ν hν Q h.toCore)
    (hvertical₁ : HasAssociatedSphereTensorNativeVerticalAdjunction (a := a') S E' F F' σ σ'
      hσ hσ' k k' μ ν hν Q h'.toCore) :
    HasAssociatedClosedJointOperators S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  have horizontal₀ := C₀.exists_nativeHorizontalIntegralAdjoint (a := a) (a' := a')
    S E F σ hσ k E' h h' ν hν
  have horizontal₁ := C₀.exists_nativeHorizontalIntegralAdjoint (a := a) (a' := a')
    S E F' σ' hσ' k' E' h h' ν hν
  exact exists_associated_closedJointOperators_of_certificates S E F F' σ σ' hσ hσ' k k' E'
    C₀ h h' ν hν Q metric₀₀ metric₁₀ metric₀₁ metric₁₁ hvertical₀ hvertical₁ horizontal₀ horizontal₁
    (fun hQA hJA ↦ C₀.exists_closed_horizontalVertical_jointRealizations
      S E _ σ _ _ σ' _ E' _ _ hQA hJA ν hν)

include hk hk' in
/-- Actual factor metrics and adjoints give the two associated closed joint operators. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_closed_jointOperators
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') :
    HasAssociatedClosedJointOperators S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q := by
  -- Both joint graphs share the metric and native bundle chosen for each corner.
  have metric₀₀ :=
    exists_nativeAssociatedTensorMetric (a := a) S E F σ hσ k hk h
  have metric₁₀ :=
    exists_nativeAssociatedTensorMetric (a := a') S E' F σ hσ k hk h'
  have metric₀₁ :=
    exists_nativeAssociatedTensorMetric (a := a) S E F' σ' hσ' k' hk' h
  have metric₁₁ :=
    exists_nativeAssociatedTensorMetric (a := a') S E' F' σ' hσ' k' hk' h'
  -- Both vertical certificates use the full same sphere operator and the same native adjoint.
  have hvertical₀ := associatedSphereTensorNativeVertical_integral_adjoint (a := a)
    S E F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Q hQ h.toCore
  have hvertical₁ := associatedSphereTensorNativeVertical_integral_adjoint (a := a')
    S E' F F' σ σ' hσ hσ' k k' hk hk' μ ν hν Q hQ h'.toCore
  exact exists_associated_closedJointOperators_of_data
    S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q
    metric₀₀ metric₁₀ metric₀₁ metric₁₁ hvertical₀ hvertical₁

end AtiyahSinger
