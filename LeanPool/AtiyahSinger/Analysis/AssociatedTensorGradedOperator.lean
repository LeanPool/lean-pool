/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorClosedJointOperators
public import LeanPool.AtiyahSinger.Analysis.GradedJointSmoothGraph

/-!
# The closed graded operator on the associated tensor square

Public module ID: M0157.

Full factor operators of arbitrary real orders yield a signed graded
operator on four native metric models. Its graph is the closure of the
smooth matrix graph. Its domain and kernel are transported products of
the two joint domains and kernels. On smooth inputs, injectivity of the
metric inclusions identifies the kernel with the four factor equations.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

/-- The two native joint graphs and their signed graded operator on the same four models. -/
def HasNativeTensorAdjointGradedGraphs {m : ℕ} {M Index : Type*} [Fintype Index]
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
      ∀ (s : A₀₀.smoothSections) (t : A₁₁.smoothSections),
        iEven (s, t) ∈ L.ker ↔
          (H₀ s = 0 ∧ V₀ s = 0) ∧ (V₁a t = 0 ∧ H₁a t = 0)

private theorem HasNativeTensorAdjointGraphs.toGraded {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (hactual : HasNativeTensorAdjointGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁') :
    HasNativeTensorAdjointGradedGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' := by
  classical
  delta HasNativeTensorAdjointGraphs at hactual
  delta HasNativeTensorAdjointGradedGraphs
  intro N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁ e₀₀ e₁₀ e₀₁ e₁₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  obtain ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, hactual⟩ := hactual
  refine ⟨H₀a, H₁a, hH₀sum, hH₁sum, ?_⟩
  intro p₀₀ p₁₀ p₀₁ p₁₁
  refine ⟨hH₀, hH₁, hV₀, hV₁, ?_⟩
  intro S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁ Even Odd Joint₀ Joint₁ Graded
    cEven cOdd iEven dSmooth
  rcases hactual with ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁,
    hcross⟩
  refine ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁, hcross, ?_⟩
  -- Specialize to precisely the original four native metric inclusions and section maps.
  have hgraded := exists_closed_gradedSmoothGraph i₀₀ i₁₁ (i₁₀.comp H₀) (i₀₁.comp V₀)
    (i₁₀.comp V₁a) (i₀₁.comp H₁a) R₀ R₁ hgraph₀ hclosed₀ hdense₀
    hgraph₁ hclosed₁ hdense₁ hcross
  obtain ⟨L, hLclosed, hLdense, hLsmoothGraph, hLdom, hLker, hL, hsmooth⟩ := hgraded
  have hi₁₀inj : Function.Injective i₁₀ :=
    (k₁₀.smoothToL2_injective η).comp S₁₀.injective
  have hi₀₁inj : Function.Injective i₀₁ :=
    (k₀₁.smoothToL2_injective η).comp S₀₁.injective
  have hzero₁₀ (v : A₁₀.smoothSections) : i₁₀ v = 0 ↔ v = 0 := by
    constructor
    · intro hv
      exact hi₁₀inj (hv.trans i₁₀.map_zero.symm)
    · intro hv
      rw [hv, i₁₀.map_zero]
  have hzero₀₁ (v : A₀₁.smoothSections) : i₀₁ v = 0 ↔ v = 0 := by
    constructor
    · intro hv
      exact hi₀₁inj (hv.trans i₀₁.map_zero.symm)
    · intro hv
      rw [hv, i₀₁.map_zero]
  have hsmoothKer (s : A₀₀.smoothSections) (t : A₁₁.smoothSections) :
      iEven (s, t) ∈ L.ker ↔
        (H₀ s = 0 ∧ V₀ s = 0) ∧ (V₁a t = 0 ∧ H₁a t = 0) := by
    simpa only [iEven, cEven, X₀, X₁, LinearMap.comp_apply, hzero₁₀, hzero₀₁] using
      hsmooth s t
  exact ⟨L, hLclosed, hLdense, hLsmoothGraph, hLdom, hLker, hL, hsmoothKer⟩


/-- Four metric models and local adjoints realize the signed graded graph. -/
def HasNativeGradedGraphComparison {m : ℕ} {M Index : Type*} [Fintype Index]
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
        HasNativeTensorAdjointGradedGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
          native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'

private theorem HasNativeJointGraphComparison.toGraded {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (transfer₀ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₀ before → localAdjoints₀ after)
    (transfer₁ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₁ before → localAdjoints₁ after)
    (h : HasNativeJointGraphComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁
      H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁) :
    HasNativeGradedGraphComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁
      H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ := by
  obtain ⟨l₀₀, l₁₀, l₀₁, l₁₁, hl₀₀, hl₁₀, hl₀₁, hl₁₁,
    hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, native₀₀, native₁₀, native₀₁, native₁₁, hactual⟩ := h
  refine ⟨l₀₀, l₁₀, l₀₁, l₁₁, hl₀₀, hl₁₀, hl₀₁, hl₁₁,
    hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, native₀₀, native₁₀, native₀₁, native₁₁, ?_⟩
  apply transfer₀ _ hactual
  intro H₀' h₁
  apply transfer₁ _ h₁
  intro H₁' h₂
  exact HasNativeTensorAdjointGraphs.toGraded η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' h₂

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

/-- The prescribed associated atlas data give the joint graphs and their signed graded graph. -/
def HasAssociatedClosedGradedOperatorsAtlas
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
  exact HasNativeGradedGraphComparison (m := n + r) (M := Z) (Index := Fin C₀.size)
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

/-- The signed graded graph with its original equivariant sphere maps. -/
def HasAssociatedClosedGradedOperatorsOfAtlasEquivariance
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
      HasAssociatedClosedGradedOperatorsAtlas (S := S) (E := E) (E' := E') (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') C₀ h h' ν hν A A' hA hA' QA JA hQA hJA

/-- The graded operator and the original joint graphs in the same four native models. -/
def HasAssociatedClosedGradedOperators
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
      HasAssociatedClosedGradedOperatorsOfAtlasEquivariance S E F F' σ σ' hσ hσ' k k' E'
        C₀ h h' ν hν Q hQA hJA

private theorem associated_closedGradedOperators_atlas_of_joint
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
      (JA : AtlasPseudodifferentialOperator A' A d)
      (hQA : QA.IsEquivariant IG σ σ' hA hA')
      (hJA : JA.IsEquivariant IG σ' σ hA' hA),
      HasAssociatedClosedJointOperatorsAtlas (S := S) (E := E) (E' := E') (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') C₀ h h' ν hν A A' hA hA' QA JA hQA hJA →
      HasAssociatedClosedGradedOperatorsAtlas (S := S) (E := E) (E' := E') (F := F) (F' := F')
        (σ := σ) (σ' := σ') (k := k) (k' := k') C₀ h h' ν hν A A' hA hA' QA JA hQA hJA := by
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' QA JA hQA hJA hactual
  delta HasAssociatedClosedJointOperatorsAtlas at hactual
  delta HasAssociatedClosedGradedOperatorsAtlas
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
  let : IsSmoothPositiveMeasure (n :=
    n + r) (associatedProductMeasure S.toIsPrincipalBundle μ ν hν) :=
    isSmoothPositiveMeasure_associatedProductMeasure S μ ν hν
  apply HasNativeJointGraphComparison.toGraded
  · intro before after transfer data
    exact HasLocalAdjointWitness.map_conclusion data transfer
  · intro before after transfer data
    exact HasLocalAdjointWitness.map_conclusion data transfer
  · exact hactual

include hk hk' in
/-- The actual associated graded matrix has its exact joint domain and kernel. -/
theorem PrincipalPseudodifferentialLocalization.exists_associated_closed_gradedOperator
    {m d : ℝ} (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (ν : Measure Y) [IsFiniteMeasure ν] [IsSmoothPositiveMeasure (n := r) ν]
    (hν : ∀ g : G, Measure.map (fun y : Y ↦ g • y) ν = ν)
    (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber ν d)
    (hQ : Q.IsEquivariant IG σ σ' hσ hσ') :
    HasAssociatedClosedGradedOperators S E F F' σ σ' hσ hσ' k k' E' C₀ h h' ν hν Q := by
  have hactual := C₀.exists_associated_closed_jointOperators
    S E F F' σ σ' hσ hσ' k k' hk hk' E' h h' ν hν Q hQ
  delta HasAssociatedClosedGradedOperators
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro hA hA' QA JA
  obtain ⟨hQA, hJA, hactual⟩ := hactual
  refine ⟨hQA, hJA, ?_⟩
  delta HasAssociatedClosedGradedOperatorsOfAtlasEquivariance
  exact associated_closedGradedOperators_atlas_of_joint S E F F' σ σ' k k' E'
    C₀ h h' ν hν _ _ hA hA' QA JA hQA hJA hactual

end AtiyahSinger
