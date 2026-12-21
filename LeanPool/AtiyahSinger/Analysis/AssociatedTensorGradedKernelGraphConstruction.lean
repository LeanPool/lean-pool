/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGradedKernelPredicates

/-!
# The four joint graphs of a native graded kernel comparison

The forward and opposite joint graphs share the same four native metric models.
The signed formal adjoint preserves the exact product domain and kernel, and the
four closed-range and finite-kernel estimates give the corresponding graded estimates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

universe u v w v' w'

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

private theorem gradedClosedRangeAndFiniteKernels {X₀ X₁ Y₀ Y₁ : Type u}
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    (R₀ : X₀ →ₗ.[ℂ] (Y₀ × Y₁)) (R₁ : X₁ →ₗ.[ℂ] (Y₀ × Y₁))
    (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁))
    (L : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁))
    (Gop La : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁))
    (hLker : L.ker = (R₀.ker.prod R₁.ker).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁).toLinearMap)
    (hLdom : L.domain = (R₀.domain.prod R₁.domain).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁).toLinearMap)
    (hL : ∀ (u : R₀.domain) (v : R₁.domain),
      (WithLp.toLp 2 (u.val, v.val),
        WithLp.toLp 2 ((R₀ u).1 - (R₁ v).1, (R₀ u).2 + (R₁ v).2)) ∈ L.graph)
    (hGker : Gop.ker = (R₁₀.ker.prod R₀₁.ker).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁).toLinearMap)
    (hGdom : Gop.domain = (R₁₀.domain.prod R₀₁.domain).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁).toLinearMap)
    (hGvalue : ∀ (u : R₁₀.domain) (v : R₀₁.domain),
      (WithLp.toLp 2 (u.val, v.val),
        WithLp.toLp 2 ((R₁₀ u).1 - (R₀₁ v).1, (R₁₀ u).2 + (R₀₁ v).2)) ∈ Gop.graph)
    (hcross : ∀ (u : R₀.domain) (v : R₁.domain),
      inner ℂ (R₀ u).1 (R₁ v).1 = inner ℂ (R₀ u).2 (R₁ v).2)
    (hcrossOdd : ∀ (u : R₁₀.domain) (v : R₀₁.domain),
      inner ℂ (R₁₀ u).1 (R₀₁ v).1 = inner ℂ (R₁₀ u).2 (R₀₁ v).2)
    (hLaker : La.ker = Gop.ker)
    (hLamap :
      let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁
      let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁
      let sEven := cEven.trans (((ContinuousLinearEquiv.refl ℂ X₀).prodCongr
        (LinearIsometryEquiv.neg ℂ (E := X₁)).toContinuousLinearEquiv).trans cEven.symm)
      let sOdd := cOdd.trans (((ContinuousLinearEquiv.refl ℂ Y₀).prodCongr
        (LinearIsometryEquiv.neg ℂ (E := Y₁)).toContinuousLinearEquiv).trans cOdd.symm)
      La.graph = Gop.graph.map (sOdd.prodCongr sEven).toLinearMap)
    (hr₀₀ : IsClosed (R₀.toFun.range : Set (Y₀ × Y₁)))
    (hr₁₀ : IsClosed (R₁₀.toFun.range : Set (X₀ × X₁)))
    (hr₀₁ : IsClosed (R₀₁.toFun.range : Set (X₀ × X₁)))
    (hr₁₁ : IsClosed (R₁.toFun.range : Set (Y₀ × Y₁)))
    (hf₀₀ : FiniteDimensional ℂ R₀.ker) (hf₁₀ : FiniteDimensional ℂ R₁₀.ker)
    (hf₀₁ : FiniteDimensional ℂ R₀₁.ker) (hf₁₁ : FiniteDimensional ℂ R₁.ker) :
    IsClosed (L.toFun.range : Set (WithLp 2 (Y₀ × Y₁))) ∧ FiniteDimensional ℂ L.ker ∧
      IsClosed (La.toFun.range : Set (WithLp 2 (X₀ × X₁))) ∧
        FiniteDimensional ℂ La.ker := by
  let Even := WithLp 2 (X₀ × X₁)
  let Odd := WithLp 2 (Y₀ × Y₁)
  let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁
  let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁
  -- Finite dimension transports through the same product-kernel inclusions.
  have hfiniteComapProd {𝓧 𝓨 𝓩 : Type u}
      [AddCommGroup 𝓧] [Module ℂ 𝓧] [AddCommGroup 𝓨] [Module ℂ 𝓨]
      [AddCommGroup 𝓩] [Module ℂ 𝓩]
      (p : Submodule ℂ 𝓧) (q : Submodule ℂ 𝓨) (c : 𝓩 ≃ₗ[ℂ] (𝓧 × 𝓨))
      (hp : FiniteDimensional ℂ p) (hq : FiniteDimensional ℂ q) :
      FiniteDimensional ℂ ((p.prod q).comap c.toLinearMap) := by
    let : FiniteDimensional ℂ p := hp
    let : FiniteDimensional ℂ q := hq
    let : FiniteDimensional ℂ (p.prod q) :=
      FiniteDimensional.of_injective (Submodule.prodEquiv p q).toLinearMap
        (Submodule.prodEquiv p q).injective
    let f := c.toLinearMap.submoduleComap (p.prod q)
    apply FiniteDimensional.of_injective f
    intro x y hxy
    apply Subtype.ext
    exact c.injective (congrArg Subtype.val hxy)
  have hLfinite : FiniteDimensional ℂ L.ker := by
    rw [hLker]
    exact hfiniteComapProd (𝓧 := X₀) (𝓨 := X₁) (𝓩 := Even)
      R₀.ker R₁.ker cEven.toLinearEquiv hf₀₀ hf₁₁
  have hLafinite : FiniteDimensional ℂ La.ker := by
    rw [hLaker, hGker]
    exact hfiniteComapProd (𝓧 := Y₀) (𝓨 := Y₁) (𝓩 := Odd)
      R₁₀.ker R₀₁.ker cOdd.toLinearEquiv hf₁₀ hf₀₁
  -- The original cross pairings and exact graded values give both actual closed ranges.
  have hLrange : IsClosed (L.toFun.range : Set Odd) :=
    isClosed_range_gradedJointOperator R₀ R₁ hr₀₀ hr₁₁ hcross L hLdom hL
  have hGoprange : IsClosed (Gop.toFun.range : Set Even) :=
    isClosed_range_gradedJointOperator R₁₀ R₀₁ hr₁₀ hr₀₁ hcrossOdd Gop hGdom hGvalue
  let sEven := cEven.trans (((ContinuousLinearEquiv.refl ℂ X₀).prodCongr
    (LinearIsometryEquiv.neg ℂ (E := X₁)).toContinuousLinearEquiv).trans cEven.symm)
  let sOdd := cOdd.trans (((ContinuousLinearEquiv.refl ℂ Y₀).prodCongr
    (LinearIsometryEquiv.neg ℂ (E := Y₁)).toContinuousLinearEquiv).trans cOdd.symm)
  have hLaRangeMap : (La.toFun.range : Set Even) =
      sEven '' (Gop.toFun.range : Set Even) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := LinearPMap.mem_range_iff.mp hy
      rw [hLamap] at hxy
      obtain ⟨w, hw, hwxy⟩ := hxy
      exact ⟨w.2, LinearPMap.mem_range_iff.mpr ⟨w.1, hw⟩, congrArg Prod.snd hwxy⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hxy⟩ := LinearPMap.mem_range_iff.mp hy
      apply LinearPMap.mem_range_iff.mpr
      refine ⟨sOdd x, ?_⟩
      rw [hLamap]
      exact ⟨(x, y), hxy, rfl⟩
  have hLarange : IsClosed (La.toFun.range : Set Even) := by
    rw [hLaRangeMap]
    exact sEven.toHomeomorph.isClosedMap _ hGoprange
  exact ⟨hLrange, hLfinite, hLarange, hLafinite⟩

private theorem exists_signedGradedKernelAdjoint
    {S₀ : Type v} {S₁ : Type w} {T₀ : Type v'} {T₁ : Type w'}
    [AddCommGroup S₀] [Module ℂ S₀] [AddCommGroup S₁] [Module ℂ S₁]
    [AddCommGroup T₀] [Module ℂ T₀] [AddCommGroup T₁] [Module ℂ T₁]
    {X₀ X₁ Y₀ Y₁ : Type u}
    [NormedAddCommGroup X₀] [InnerProductSpace ℂ X₀] [CompleteSpace X₀]
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℂ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Y₁] [InnerProductSpace ℂ Y₁] [CompleteSpace Y₁]
    (i₀ : S₀ →ₗ[ℂ] X₀) (i₁ : S₁ →ₗ[ℂ] X₁)
    (j₀ : T₀ →ₗ[ℂ] Y₀) (j₁ : T₁ →ₗ[ℂ] Y₁)
    (h₀ : S₀ →ₗ[ℂ] Y₀) (v₀ : S₀ →ₗ[ℂ] Y₁)
    (v₁ : S₁ →ₗ[ℂ] Y₀) (h₁ : S₁ →ₗ[ℂ] Y₁)
    (h₀a : T₀ →ₗ[ℂ] X₀) (v₁a : T₀ →ₗ[ℂ] X₁)
    (v₀a : T₁ →ₗ[ℂ] X₀) (h₁a : T₁ →ₗ[ℂ] X₁)
    (hh₀ : ∀ s t, inner ℂ (h₀ s) (j₀ t) = inner ℂ (i₀ s) (h₀a t))
    (hv₀ : ∀ s t, inner ℂ (v₀ s) (j₁ t) = inner ℂ (i₀ s) (v₀a t))
    (hv₁ : ∀ s t, inner ℂ (v₁ s) (j₀ t) = inner ℂ (i₁ s) (v₁a t))
    (hh₁ : ∀ s t, inner ℂ (h₁ s) (j₁ t) = inner ℂ (i₁ s) (h₁a t))
    (R₀ : X₀ →ₗ.[ℂ] (Y₀ × Y₁)) (R₁ : X₁ →ₗ.[ℂ] (Y₀ × Y₁))
    (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁))
    (hR₁₀ : R₁₀.graph = (j₀.prod (h₀a.prod v₁a)).range.topologicalClosure)
    (hc₁₀ : R₁₀.IsClosed) (hd₁₀ : Dense (R₁₀.domain : Set Y₀))
    (hR₀₁ : R₀₁.graph = (j₁.prod (v₀a.prod h₁a)).range.topologicalClosure)
    (hc₀₁ : R₀₁.IsClosed) (hd₀₁ : Dense (R₀₁.domain : Set Y₁))
    (hcross : ∀ (x : R₀.domain) (y : R₁.domain),
      inner ℂ (R₀ x).1 (R₁ y).1 = inner ℂ (R₀ x).2 (R₁ y).2)
    (hcrossOdd : ∀ (x : R₁₀.domain) (y : R₀₁.domain),
      inner ℂ (R₁₀ x).1 (R₀₁ y).1 = inner ℂ (R₁₀ x).2 (R₀₁ y).2) :
    let Even := WithLp 2 (X₀ × X₁)
    let Odd := WithLp 2 (Y₀ × Y₁)
    let cEven := WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁
    let cOdd := WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁
    let iEven := cEven.symm.toLinearMap.comp (i₀.prodMap i₁)
    let jOdd := cOdd.symm.toLinearMap.comp (j₀.prodMap j₁)
    let dSmooth := cOdd.symm.toLinearMap.comp ((h₀.coprod (-v₁)).prod (v₀.coprod h₁))
    let aSmooth := cEven.symm.toLinearMap.comp ((h₀a.coprod v₀a).prod ((-v₁a).coprod h₁a))
    ∀ (L : Even →ₗ.[ℂ] Odd),
      L.graph = (iEven.prod dSmooth).range.topologicalClosure →
      L.domain = (R₀.domain.prod R₁.domain).comap cEven.toLinearMap →
      L.ker = (R₀.ker.prod R₁.ker).comap cEven.toLinearMap →
      (∀ (x : R₀.domain) (y : R₁.domain),
        (WithLp.toLp 2 (x.val, y.val),
          WithLp.toLp 2 ((R₀ x).1 - (R₁ y).1, (R₀ x).2 + (R₁ y).2)) ∈ L.graph) →
      ∃ La : Odd →ₗ.[ℂ] Even,
        La.IsClosed ∧ Dense (La.domain : Set Odd) ∧
        La.domain = (R₁₀.domain.prod R₀₁.domain).comap cOdd.toLinearMap ∧
        La.ker = (R₁₀.ker.prod R₀₁.ker).comap cOdd.toLinearMap ∧
        La.graph = (jOdd.prod aSmooth).range.topologicalClosure ∧ L.IsFormalAdjoint La ∧
        (IsClosed (R₀.toFun.range : Set (Y₀ × Y₁)) →
        IsClosed (R₁₀.toFun.range : Set (X₀ × X₁)) →
        IsClosed (R₀₁.toFun.range : Set (X₀ × X₁)) →
        IsClosed (R₁.toFun.range : Set (Y₀ × Y₁)) →
        FiniteDimensional ℂ R₀.ker → FiniteDimensional ℂ R₁₀.ker →
        FiniteDimensional ℂ R₀₁.ker → FiniteDimensional ℂ R₁.ker →
        IsClosed (L.toFun.range : Set Odd) ∧ FiniteDimensional ℂ L.ker ∧
          IsClosed (La.toFun.range : Set Even) ∧ FiniteDimensional ℂ La.ker) := by
  intro Even Odd cEven cOdd iEven jOdd dSmooth aSmooth L hLgraph hLdom hLker hL
  obtain ⟨Gop, hGclosed, hGdense, hGgraph, hGdom, hGker, hGvalue, _⟩ :=
    exists_closed_gradedSmoothGraph j₀ j₁ h₀a v₁a v₀a h₁a R₁₀ R₀₁
      hR₁₀ hc₁₀ hd₁₀ hR₀₁ hc₀₁ hd₀₁ hcrossOdd
  obtain ⟨La, hLaclosed, hLadense, hLadom, hLaker, hLamap, hLagraph, hformal⟩ :=
    exists_closed_gradedFormalAdjoint i₀ i₁ j₀ j₁ h₀ v₀ v₁ h₁ h₀a v₁a v₀a h₁a
      hh₀ hv₀ hv₁ hh₁ L Gop R₁₀ R₀₁ hLgraph hGgraph hGclosed hGdense hGdom hGker
  exact ⟨La, hLaclosed, hLadense, hLadom.trans hGdom, hLaker.trans hGker, hLagraph, hformal,
    gradedClosedRangeAndFiniteKernels R₀ R₁ R₁₀ R₀₁ L Gop La
      hLker hLdom hL hGker hGdom hGvalue hcross hcrossOdd hLaker hLamap⟩

/-- A conclusion on the common signed graded graphs after the four joint Green estimates. -/
def NativeGradedKernelContinuation {m : ℕ} {M : Type*}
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
  ∀ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
    (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
    IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀) (atlasSectionPairing A₁₀ l₁₀) H₀ H₀a →
    IsIntegralSectionAdjoint η (atlasSectionPairing A₀₁ l₀₁) (atlasSectionPairing A₁₁ l₁₁) H₁ H₁a →
    ∀ (R₀ : X₀ →ₗ.[ℂ] (Y₀ × Y₁)) (R₁ : X₁ →ₗ.[ℂ] (Y₀ × Y₁))
      (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁))
      (L : Even →ₗ.[ℂ] Odd) (La : Odd →ₗ.[ℂ] Even),
      R₀.graph = (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.topologicalClosure →
      R₁.graph = (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.topologicalClosure →
      R₁₀.graph = (i₁₀.prod ((i₀₀.comp H₀a).prod (i₁₁.comp V₁))).range.topologicalClosure →
      R₀₁.graph = (i₀₁.prod ((i₀₀.comp V₀a).prod (i₁₁.comp H₁))).range.topologicalClosure →
      (IsClosed (R₀.toFun.range : Set (Y₀ × Y₁)) →
        IsClosed (R₁₀.toFun.range : Set (X₀ × X₁)) →
        IsClosed (R₀₁.toFun.range : Set (X₀ × X₁)) →
        IsClosed (R₁.toFun.range : Set (Y₀ × Y₁)) →
        FiniteDimensional ℂ R₀.ker → FiniteDimensional ℂ R₁₀.ker →
        FiniteDimensional ℂ R₀₁.ker → FiniteDimensional ℂ R₁.ker →
        IsClosed (L.toFun.range : Set Odd) ∧ FiniteDimensional ℂ L.ker ∧
          IsClosed (La.toFun.range : Set Even) ∧ FiniteDimensional ℂ La.ker) →
      finish R₀ R₁ R₁₀ R₀₁ L La

private theorem nativeMetric_inner_smoothToL2 {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    {E : M → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (l : ContinuousHermitianMetric E) {rank : ℕ} (native : NativeAtlasMetricModel A l rank) :
    letI := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
    let S := SmoothAtlasNativeComparison.sectionEquiv A native.bundle native.comparison
    let i := (native.metric.smoothToL2 η).comp S.toLinearMap
    ∀ u v : A.smoothSections,
      inner ℂ (i u) (i v) = ∫ z, (l.toCore z).inner (u.val z) (v.val z) ∂η := by
  let := modelTopology (EuclideanSpace ℂ (Fin native.bundle.rank)) native.bundle.Fiber
  intro S i u v
  change inner ℂ (native.metric.smoothToL2 η (S u)) (native.metric.smoothToL2 η (S v)) = _
  rw [native.metric.inner_smoothToL2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ native.pairing_eq z (u.val z) (v.val z)

private def HasNativeGradedKernelOppositeGraphs {m : ℕ} {M : Type*}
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
    ∀ (H₀a : A₁₀.smoothSections →ₗ[ℂ] A₀₀.smoothSections)
      (H₁a : A₁₁.smoothSections →ₗ[ℂ] A₀₁.smoothSections),
      IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀)
        (atlasSectionPairing A₁₀ l₁₀) H₀ H₀a →
      IsIntegralSectionAdjoint η (atlasSectionPairing A₀₁ l₀₁)
        (atlasSectionPairing A₁₁ l₁₁) H₁ H₁a →
      IsIntegralSectionAdjoint η (atlasSectionPairing A₀₀ l₀₀)
        (atlasSectionPairing A₀₁ l₀₁) V₀ V₀a →
      IsIntegralSectionAdjoint η (atlasSectionPairing A₁₀ l₁₀)
        (atlasSectionPairing A₁₁ l₁₁) V₁ V₁a →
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
      ∀ (R₀ : Joint₀) (R₁ : Joint₁),
        R₀.graph = (i₀₀.prod ((i₁₀.comp H₀).prod (i₀₁.comp V₀))).range.topologicalClosure →
        R₁.graph = (i₁₁.prod ((i₁₀.comp V₁a).prod (i₀₁.comp H₁a))).range.topologicalClosure →
        (∀ (u : R₀.domain) (v : R₁.domain),
          inner ℂ (R₀ u).1 (R₁ v).1 = inner ℂ (R₀ u).2 (R₁ v).2) →
        ∀ L : Graded,
          L.graph = (iEven.prod dSmooth).range.topologicalClosure →
          L.domain = (R₀.domain.prod R₁.domain).comap cEven.toLinearMap →
          L.ker = (R₀.ker.prod R₁.ker).comap cEven.toLinearMap →
          (∀ (u : R₀.domain) (v : R₁.domain),
            (WithLp.toLp 2 (u.val, v.val),
              WithLp.toLp 2 ((R₀ u).1 - (R₁ v).1, (R₀ u).2 + (R₁ v).2)) ∈ L.graph) →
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

private theorem nativeGradedKernelOppositeGraphs {m : ℕ} {M : Type*}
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
    (finish : NativeGradedKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁)
    (opposite : HasOppositeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a)
    (complete : NativeGradedKernelContinuation η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a finish) :
    HasNativeGradedKernelOppositeGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a finish := by
  delta HasNativeGradedKernelOppositeGraphs
  intro N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  intro H₀a H₁a hH₀ hH₁ hV₀ hV₁ S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁
    Even Odd Joint₀ Joint₁ Graded cEven cOdd iEven dSmooth
    R₀ R₁ hgraph₀ hgraph₁ hcross L hLgraph hLdom hLker hL
  -- Close the opposite pairs on those same native models and original integral adjunctions.
  obtain ⟨R₁₀, R₀₁, hR₁₀, hc₁₀, hd₁₀, hR₀₁, hc₀₁, hd₀₁, hcrossOdd⟩ :=
    opposite
      l₀₀ l₁₀ l₀₁ l₁₁ N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁
      native₀₀.comparison.iso native₁₀.comparison.iso
      native₀₁.comparison.iso native₁₁.comparison.iso
      native₀₀.comparison.smooth_to_native native₀₀.comparison.smooth_from_native
      native₁₀.comparison.smooth_to_native native₁₀.comparison.smooth_from_native
      native₀₁.comparison.smooth_to_native native₀₁.comparison.smooth_from_native
      native₁₁.comparison.smooth_to_native native₁₁.comparison.smooth_from_native
      native₀₀.pairing_eq native₁₀.pairing_eq native₀₁.pairing_eq native₁₁.pairing_eq
      H₀a H₁a hH₀ hH₁ hV₀ hV₁
  refine ⟨R₁₀, R₀₁, hR₁₀, hc₁₀, hd₁₀, hR₀₁, hc₀₁, hd₀₁, hcrossOdd, ?_⟩
  intro jOdd aSmooth
  -- The same native metric inclusions preserve all four original integral pairings.
  have hinner₀₀ (u v : A₀₀.smoothSections) :
      inner ℂ (i₀₀ u) (i₀₀ v) = ∫ z, (l₀₀.toCore z).inner (u.val z) (v.val z) ∂η :=
    nativeMetric_inner_smoothToL2 η A₀₀ l₀₀ native₀₀ u v
  have hinner₁₀ (u v : A₁₀.smoothSections) :
      inner ℂ (i₁₀ u) (i₁₀ v) = ∫ z, (l₁₀.toCore z).inner (u.val z) (v.val z) ∂η :=
    nativeMetric_inner_smoothToL2 η A₁₀ l₁₀ native₁₀ u v
  have hinner₀₁ (u v : A₀₁.smoothSections) :
      inner ℂ (i₀₁ u) (i₀₁ v) = ∫ z, (l₀₁.toCore z).inner (u.val z) (v.val z) ∂η :=
    nativeMetric_inner_smoothToL2 η A₀₁ l₀₁ native₀₁ u v
  have hinner₁₁ (u v : A₁₁.smoothSections) :
      inner ℂ (i₁₁ u) (i₁₁ v) = ∫ z, (l₁₁.toCore z).inner (u.val z) (v.val z) ∂η :=
    nativeMetric_inner_smoothToL2 η A₁₁ l₁₁ native₁₁ u v
  have hH₀core (u : A₀₀.smoothSections) (v : A₁₀.smoothSections) :
      inner ℂ (i₁₀ (H₀ u)) (i₁₀ v) = inner ℂ (i₀₀ u) (i₀₀ (H₀a v)) := by
    rw [hinner₁₀, hinner₀₀]
    exact hH₀ u v
  have hV₀core (u : A₀₀.smoothSections) (v : A₀₁.smoothSections) :
      inner ℂ (i₀₁ (V₀ u)) (i₀₁ v) = inner ℂ (i₀₀ u) (i₀₀ (V₀a v)) := by
    rw [hinner₀₁, hinner₀₀]
    exact hV₀ u v
  have hV₁core (u : A₁₀.smoothSections) (v : A₁₁.smoothSections) :
      inner ℂ (i₁₁ (V₁ u)) (i₁₁ v) = inner ℂ (i₁₀ u) (i₁₀ (V₁a v)) := by
    rw [hinner₁₁, hinner₁₀]
    exact hV₁ u v
  have hH₁core (u : A₀₁.smoothSections) (v : A₁₁.smoothSections) :
      inner ℂ (i₁₁ (H₁ u)) (i₁₁ v) = inner ℂ (i₀₁ u) (i₀₁ (H₁a v)) := by
    rw [hinner₁₁, hinner₀₁]
    exact hH₁ u v
  have hV₁rev (u : A₁₁.smoothSections) (v : A₁₀.smoothSections) :
      inner ℂ (i₁₀ (V₁a u)) (i₁₀ v) = inner ℂ (i₁₁ u) (i₁₁ (V₁ v)) := by
    simpa only [inner_conj_symm] using (congrArg conj (hV₁core v u)).symm
  have hH₁rev (u : A₁₁.smoothSections) (v : A₀₁.smoothSections) :
      inner ℂ (i₀₁ (H₁a u)) (i₀₁ v) = inner ℂ (i₁₁ u) (i₁₁ (H₁ v)) := by
    simpa only [inner_conj_symm] using (congrArg conj (hH₁core v u)).symm
  -- Correct both vertical signs in the actual opposite graph to obtain the literal transpose.
  obtain ⟨La, hLaclosed, hLadense, hLadom, hLaker, hLagraph, hformal, hRange⟩ :=
    exists_signedGradedKernelAdjoint i₀₀ i₁₁ i₁₀ i₀₁
      (i₁₀.comp H₀) (i₀₁.comp V₀) (i₁₀.comp V₁a) (i₀₁.comp H₁a)
      (i₀₀.comp H₀a) (i₁₁.comp V₁) (i₀₀.comp V₀a) (i₁₁.comp H₁)
      hH₀core hV₀core hV₁rev hH₁rev R₀ R₁ R₁₀ R₀₁
      hR₁₀ hc₁₀ hd₁₀ hR₀₁ hc₀₁ hd₀₁ hcross hcrossOdd L hLgraph hLdom hLker hL
  exact ⟨La, hLaclosed, hLadense, hLadom, hLaker, hLagraph, hformal,
    complete H₀a H₁a hH₀ hH₁ R₀ R₁ R₁₀ R₀₁ L La hgraph₀ hgraph₁ hR₁₀ hR₀₁ hRange⟩

private theorem nativeGradedKernelGraphs {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (opposite : HasOppositeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a)
    (complete : NativeGradedKernelContinuation η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a finish)
    (hactual : HasNativeTensorAdjointGradedGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁') :
    HasNativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' finish := by
  classical
  delta HasNativeTensorAdjointGradedGraphs at hactual
  delta HasNativeGradedKernelGraphs
  let N₀₀ := native₀₀.bundle
  let N₁₀ := native₁₀.bundle
  let N₀₁ := native₀₁.bundle
  let N₁₁ := native₁₁.bundle
  let k₀₀ := native₀₀.metric
  let k₁₀ := native₁₀.metric
  let k₀₁ := native₀₁.metric
  let k₁₁ := native₁₁.metric
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  obtain ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, hactual⟩ := hactual
  refine ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, ?_⟩
  intro S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁ Even Odd Joint₀ Joint₁ Graded
    cEven cOdd iEven dSmooth
  obtain ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁, hcross, L,
    hLclosed, hLdense, hLgraph, hLdom, hLker, hL, hsmoothKer⟩ := hactual
  refine ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁,
    hcross, L, hLclosed, hLdense, hLgraph, hLdom, hLker, hL, hsmoothKer, ?_⟩
  exact nativeGradedKernelOppositeGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a finish opposite complete
    H₀a H₁a hH₀ hH₁ hV₀ hV₁ R₀ R₁ hgraph₀ hgraph₁ hcross L hLgraph hLdom hLker hL

/-- A conclusion over the four native metric models and their prescribed pairings. -/
def HasNativeGradedKernelModelContinuation {m : ℕ} {M : Type*}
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
    (finish : NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁) : Prop :=
  ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
      (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
      (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
      (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
      (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
      (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
      A₀₀.IsSmoothHermitianMetric l₀₀ → A₁₀.IsSmoothHermitianMetric l₁₀ →
      A₀₁.IsSmoothHermitianMetric l₀₁ → A₁₁.IsSmoothHermitianMetric l₁₁ →
      p₀₀ l₀₀ → p₁₀ l₁₀ → p₀₁ l₀₁ → p₁₁ l₁₁ →
      NativeGradedKernelContinuation η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a
        (finish l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁)

/-- Transfer the final conclusion while retaining all metric and operator witnesses. -/
theorem HasNativeGradedKernelModelContinuation.map_conclusion {m : ℕ} {M : Type*}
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
    (before after : NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁)
    (transfer : ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
      (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
      (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
      (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
      (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
      (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.bundle.rank)) native₀₀.bundle.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.bundle.rank)) native₁₀.bundle.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.bundle.rank)) native₀₁.bundle.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.bundle.rank)) native₁₁.bundle.Fiber
      let X₀ := native₀₀.metric.L2SectionSpace η
      let X₁ := native₁₁.metric.L2SectionSpace η
      let Y₀ := native₁₀.metric.L2SectionSpace η
      let Y₁ := native₀₁.metric.L2SectionSpace η
      ∀ (R₀ : X₀ →ₗ.[ℂ] (Y₀ × Y₁)) (R₁ : X₁ →ₗ.[ℂ] (Y₀ × Y₁))
        (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁))
        (L : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁))
        (La : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁)),
        before l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La →
        after l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La)
    (h : HasNativeGradedKernelModelContinuation η A₀₀ A₁₀ A₀₁ A₁₁
      p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a before) :
    HasNativeGradedKernelModelContinuation η A₀₀ A₁₀ A₀₁ A₁₁
      p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a after := by
  intro l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
    hl₀₀ hl₁₀ hl₀₁ hl₁₁ hpure₀₀ hpure₁₀ hpure₀₁ hpure₁₁
  delta NativeGradedKernelContinuation
  intro N₀₀ N₁₀ N₀₁ N₁₁ k₀₀ k₁₀ k₀₁ k₁₁
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  intro S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁ Even Odd
    H₀a H₁a hH₀ hH₁ R₀ R₁ R₁₀ R₀₁ L La hgraph₀ hgraph₁ hR₁₀ hR₀₁ hRange
  exact transfer l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁ R₀ R₁ R₁₀ R₀₁ L La
    (h l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
      hl₀₀ hl₁₀ hl₀₁ hl₁₁ hpure₀₀ hpure₁₀ hpure₀₁ hpure₁₁
      H₀a H₁a hH₀ hH₁ R₀ R₁ R₁₀ R₀₁ L La hgraph₀ hgraph₁ hR₁₀ hR₀₁ hRange)

/-- Extend a closed graded comparison to the opposite graphs and the common Green data. -/
theorem HasNativeGradedGraphComparison.toKernelComparison {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (hactual : HasNativeGradedGraphComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁)
    (opposite : HasOppositeJointL2Realizations η A₀₀ A₁₀ A₀₁ A₁₁ H₀ H₁ V₀ V₁ V₀a V₁a)
    (transfer₀ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₀ before → localAdjoints₀ after)
    (transfer₁ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₁ before → localAdjoints₁ after)
    (complete : HasNativeGradedKernelModelContinuation η A₀₀ A₁₀ A₀₁ A₁₁
      p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a finish) :
    HasNativeGradedKernelComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁ rank₀₀ rank₁₀ rank₀₁ rank₁₁
      H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ finish := by
  obtain ⟨l₀₀, l₁₀, l₀₁, l₁₁, hl₀₀, hl₁₀, hl₀₁, hl₁₁,
    hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, native₀₀, native₁₀, native₀₁, native₁₁, hactual⟩ := hactual
  refine ⟨l₀₀, l₁₀, l₀₁, l₁₁, native₀₀, native₁₀, native₀₁, native₁₁,
    hl₀₀, hl₁₀, hl₀₁, hl₁₁, hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, ?_⟩
  apply transfer₀ _ hactual
  intro H₀' h₁
  apply transfer₁ _ h₁
  intro H₁' h₂
  exact nativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁'
    (finish l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁) opposite
    (complete l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁
      hl₀₀ hl₁₀ hl₀₁ hl₁₁ hpure₀₀ hpure₁₀ hpure₀₁ hpure₁₁) h₂

/-- Extract the closed-range and finite-kernel properties of the four prescribed joint maps. -/
theorem HasFourJointGreenKernelData.range_finite {n m : ℕ}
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
      HasFourJointGreenKernelData μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁ modelD₀ modelD₁ modelC₀ modelC₁
        model₀ model₁ model₂ model₃ R₀₀ R₁₁ R₁₀ R₀₁ →
      IsClosed (R₀₀.toFun.range : Set (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) ∧
      IsClosed (R₁₀.toFun.range : Set (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) ∧
      IsClosed (R₀₁.toFun.range : Set (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) ∧
      IsClosed (R₁₁.toFun.range : Set (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) ∧
      FiniteDimensional ℂ R₀₀.ker ∧ FiniteDimensional ℂ R₁₀.ker ∧
      FiniteDimensional ℂ R₀₁.ker ∧ FiniteDimensional ℂ R₁₁.ker := by
  intro ND₀ ND₁ NC₀ NC₁ N₀ N₁ N₂ N₃ kD₀ kD₁ kC₀ kC₁ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro R₀₀ R₁₁ R₁₀ R₀₁ h
  delta HasFourJointGreenKernelData at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hr₀₀, hr₁₀, hr₀₁, hr₁₁, hf₀₀, hf₁₀, hf₀₁, hf₁₁⟩ := h
  exact ⟨hr₀₀, hr₁₀, hr₀₁, hr₁₁, hf₀₀, hf₁₀, hf₀₁, hf₁₁⟩

/-- A transfer of conclusions using the two exact product-kernel identities. -/
def NativeGradedKernelConclusionTransfer {m : ℕ} {M : Type*}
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
    (before after : NativeGradedKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.bundle.rank)) native₀₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.bundle.rank)) native₁₀.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.bundle.rank)) native₀₁.bundle.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.bundle.rank)) native₁₁.bundle.Fiber
  let X₀ := native₀₀.metric.L2SectionSpace η
  let X₁ := native₁₁.metric.L2SectionSpace η
  let Y₀ := native₁₀.metric.L2SectionSpace η
  let Y₁ := native₀₁.metric.L2SectionSpace η
  ∀ (R₀ : X₀ →ₗ.[ℂ] (Y₀ × Y₁)) (R₁ : X₁ →ₗ.[ℂ] (Y₀ × Y₁))
    (R₁₀ : Y₀ →ₗ.[ℂ] (X₀ × X₁)) (R₀₁ : Y₁ →ₗ.[ℂ] (X₀ × X₁))
    (L : WithLp 2 (X₀ × X₁) →ₗ.[ℂ] WithLp 2 (Y₀ × Y₁))
    (La : WithLp 2 (Y₀ × Y₁) →ₗ.[ℂ] WithLp 2 (X₀ × X₁)),
    L.ker = (R₀.ker.prod R₁.ker).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ X₀ X₁).toLinearMap →
    La.ker = (R₁₀.ker.prod R₀₁.ker).comap
      (WithLp.prodContinuousLinearEquiv 2 ℂ Y₀ Y₁).toLinearMap →
    before R₀ R₁ R₁₀ R₀₁ L La → after R₀ R₁ R₁₀ R₀₁ L La

/-- Preserve all six graph witnesses while transporting the final conclusion. -/
theorem HasNativeGradedKernelGraphs.map_conclusion {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (before after : NativeGradedKernelConclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁)
    (transfer : NativeGradedKernelConclusionTransfer η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ before after)
    (h : HasNativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' before) :
    HasNativeGradedKernelGraphs η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
      native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' after := by
  delta HasNativeGradedKernelGraphs at h ⊢
  obtain ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, h⟩ := h
  refine ⟨H₀a, H₁a, hH₀sum, hH₁sum, hH₀, hH₁, hV₀, hV₁, ?_⟩
  intro S₀₀ i₀₀ S₁₀ i₁₀ S₀₁ i₀₁ S₁₁ i₁₁ X₀ X₁ Y₀ Y₁ Even Odd Joint₀ Joint₁ Graded
    cEven cOdd iEven dSmooth
  obtain ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁, hcross, L,
    hLclosed, hLdense, hLgraph, hLdom, hLker, hL, hsmoothKer, h⟩ := h
  refine ⟨R₀, R₁, hgraph₀, hclosed₀, hdense₀, hgraph₁, hclosed₁, hdense₁,
    hcross, L, hLclosed, hLdense, hLgraph, hLdom, hLker, hL, hsmoothKer, ?_⟩
  obtain ⟨R₁₀, R₀₁, hR₁₀, hc₁₀, hd₁₀, hR₀₁, hc₀₁, hd₀₁, hcrossOdd, h⟩ := h
  refine ⟨R₁₀, R₀₁, hR₁₀, hc₁₀, hd₁₀, hR₀₁, hc₀₁, hd₀₁, hcrossOdd, ?_⟩
  intro jOdd aSmooth
  obtain ⟨La, hLaclosed, hLadense, hLadom, hLaker, hLagraph, hformal, h⟩ := h
  exact ⟨La, hLaclosed, hLadense, hLadom, hLaker, hLagraph, hformal,
    transfer R₀ R₁ R₁₀ R₀₁ L La hLker hLaker h⟩

/-- Transfer a graded conclusion uniformly over the four prescribed native metric models. -/
def NativeGradedKernelModelConclusionTransfer {m : ℕ} {M : Type*}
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
    (before after : NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁) : Prop :=
  ∀ (l₀₀ : ContinuousHermitianMetric E₀₀) (l₁₀ : ContinuousHermitianMetric E₁₀)
      (l₀₁ : ContinuousHermitianMetric E₀₁) (l₁₁ : ContinuousHermitianMetric E₁₁)
      (native₀₀ : NativeAtlasMetricModel A₀₀ l₀₀ rank₀₀)
      (native₁₀ : NativeAtlasMetricModel A₁₀ l₁₀ rank₁₀)
      (native₀₁ : NativeAtlasMetricModel A₀₁ l₀₁ rank₀₁)
      (native₁₁ : NativeAtlasMetricModel A₁₁ l₁₁ rank₁₁),
      NativeGradedKernelConclusionTransfer η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
        native₀₀ native₁₀ native₀₁ native₁₁
        (before l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁)
        (after l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁)

/-- Preserve the four models and local adjoints while transporting the graded conclusion. -/
theorem HasNativeGradedKernelComparison.map_conclusion {m : ℕ} {M Index : Type*} [Fintype Index]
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
    (before after : NativeGradedKernelModelConclusion η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁)
    (transfer₀ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₀ before → localAdjoints₀ after)
    (transfer₁ : ∀ {before after}, (∀ adjoints, before adjoints → after adjoints) →
      localAdjoints₁ before → localAdjoints₁ after)
    (transfer : NativeGradedKernelModelConclusionTransfer η A₀₀ A₁₀ A₀₁ A₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ before after)
    (h : HasNativeGradedKernelComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ before) :
    HasNativeGradedKernelComparison η A₀₀ A₁₀ A₀₁ A₁₁ p₀₀ p₁₀ p₀₁ p₁₁
      rank₀₀ rank₁₀ rank₀₁ rank₁₁ H₀ H₁ V₀ V₁ V₀a V₁a localAdjoints₀ localAdjoints₁ after := by
  obtain ⟨l₀₀, l₁₀, l₀₁, l₁₁, native₀₀, native₁₀, native₀₁, native₁₁,
    hl₀₀, hl₁₀, hl₀₁, hl₁₁, hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, h⟩ := h
  refine ⟨l₀₀, l₁₀, l₀₁, l₁₁, native₀₀, native₁₀, native₀₁, native₁₁,
    hl₀₀, hl₁₀, hl₀₁, hl₁₁, hpure₀₀, hpure₁₀, hpure₀₁, hpure₁₁, ?_⟩
  apply transfer₀ _ h
  intro H₀' h₁
  apply transfer₁ _ h₁
  intro H₁' h₂
  exact HasNativeGradedKernelGraphs.map_conclusion η A₀₀ A₁₀ A₀₁ A₁₁ l₀₀ l₁₀ l₀₁ l₁₁
    native₀₀ native₁₀ native₀₁ native₁₁ H₀ H₁ V₀ V₁ V₀a V₁a H₀' H₁' _ _
    (transfer l₀₀ l₁₀ l₀₁ l₁₁ native₀₀ native₁₀ native₀₁ native₁₁) h₂

/-- Apply the four-joint theorem and its range consequences using the same metric models. -/
theorem HasFourJointGreenMetricComparison.with_range_conclusion {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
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
    {H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {H₀ : AT.smoothSections →ₗ[ℂ] AU.smoothSections}
    {V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections}
    {V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections}
    {Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections}
    {Pc : AtlasPseudodifferentialOperator AC AC' 1}
    {Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1}
    {paired₀ : ContinuousHermitianMetric F₀ → Prop} {paired₁ : ContinuousHermitianMetric F₁ → Prop}
    {paired₂ : ContinuousHermitianMetric F₂ → Prop} {paired₃ : ContinuousHermitianMetric F₃ → Prop}
    {gram₀ : ContinuousHermitianMetric C₀ → Prop} {gram₁ : ContinuousHermitianMetric C₁ → Prop}
    {gramD₀ : ContinuousHermitianMetric D₀ → Prop} {gramD₁ : ContinuousHermitianMetric D₁ → Prop}
    {eval : Evaluation → Prop}
    {eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop}
    {eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop}
    {evalPlus : EvaluationPlus → Prop}
    {evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop}
    {evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop}
    (hfour : HasFourJointGreenMetricComparison μ η AT AU AT' AU' AC AC' AK₀ AK₁
      H H₀ V V' Va Va' Pc Pcp paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ gramD₀ gramD₁
      eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁) {conclusion : Prop} :
    ∀ {l₀ : ContinuousHermitianMetric F₀} {l₁ : ContinuousHermitianMetric F₁}
    {l₂ : ContinuousHermitianMetric F₂} {l₃ : ContinuousHermitianMetric F₃}
    {d₀ : ContinuousHermitianMetric D₀} {d₁ : ContinuousHermitianMetric D₁}
    {c₀ : ContinuousHermitianMetric C₀} {c₁ : ContinuousHermitianMetric C₁}
    {modelD₀ : NativeGreenMetricModel AK₀ d₀} {modelD₁ : NativeGreenMetricModel AK₁ d₁}
    {modelC₀ : NativeGreenMetricModel AC c₀} {modelC₁ : NativeGreenMetricModel AC' c₁}
    {model₀ : NativeGreenMetricModel AT l₀} {model₁ : NativeGreenMetricModel AU l₁}
    {model₂ : NativeGreenMetricModel AT' l₂} {model₃ : NativeGreenMetricModel AU' l₃},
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
    ∀ {H₀a : AU.smoothSections →ₗ[ℂ] AT.smoothSections},
      (∀ u v, (∫ z, (l₁.toCore z).inner ((H₀ u).val z) (v.val z) ∂η) =
        ∫ z, (l₀.toCore z).inner (u.val z) ((H₀a v).val z) ∂η) →
    ∀ {H₁a : AU'.smoothSections →ₗ[ℂ] AT'.smoothSections},
      (∀ u v, (∫ z, (l₃.toCore z).inner ((H u).val z) (v.val z) ∂η) =
        ∫ z, (l₂.toCore z).inner (u.val z) ((H₁a v).val z) ∂η) →
    let i₀ := model₀.toL2 η
    let i₁ := model₁.toL2 η
    let i₂ := model₂.toL2 η
    let i₃ := model₃.toL2 η
    ∀ {R₀₀ : k₀.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₁ : k₃.L2SectionSpace η →ₗ.[ℂ] (k₁.L2SectionSpace η × k₂.L2SectionSpace η)}
      {R₁₀ : k₁.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)}
      {R₀₁ : k₂.L2SectionSpace η →ₗ.[ℂ] (k₀.L2SectionSpace η × k₃.L2SectionSpace η)},
      R₀₀.graph = (i₀.prod ((i₁.comp H₀).prod (i₂.comp V))).range.topologicalClosure →
      R₁₁.graph = (i₃.prod ((i₁.comp Va').prod (i₂.comp H₁a))).range.topologicalClosure →
      R₁₀.graph = (i₁.prod ((i₀.comp H₀a).prod (i₃.comp V'))).range.topologicalClosure →
      R₀₁.graph = (i₂.prod ((i₀.comp Va).prod (i₃.comp H))).range.topologicalClosure →
      (IsClosed (R₀₀.toFun.range : Set (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) →
        IsClosed (R₁₀.toFun.range : Set (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) →
        IsClosed (R₀₁.toFun.range : Set (k₀.L2SectionSpace η × k₃.L2SectionSpace η)) →
        IsClosed (R₁₁.toFun.range : Set (k₁.L2SectionSpace η × k₂.L2SectionSpace η)) →
        FiniteDimensional ℂ R₀₀.ker → FiniteDimensional ℂ R₁₀.ker →
        FiniteDimensional ℂ R₀₁.ker → FiniteDimensional ℂ R₁₁.ker → conclusion) →
      HasFourJointGreenKernelData μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁
        modelD₀ modelD₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
        R₀₀ R₁₁ R₁₀ R₀₁ ∧ conclusion := by
  classical
  intro l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁ modelD₀ modelD₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
    ND₀ ND₁ NC₀ NC₁ N₀ N₁ N₂ N₃ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro hl₀ hl₁ hl₂ hl₃ hp₀ hp₁ hp₂ hp₃ hg₀ hg₁ hgD₀ hgD₁ H₀a hH₀ H₁a hH₁
    i₀ i₁ i₂ i₃ R₀₀ R₁₁ R₁₀ R₀₁ hgraph₀₀ hgraph₁₁ hgraph₁₀ hgraph₀₁ hRange
  let Γ₀ : AtlasBundlePresentation AT := Classical.choice (nonempty_atlasBundlePresentation AT)
  let Γ₁ : AtlasBundlePresentation AU := Classical.choice (nonempty_atlasBundlePresentation AU)
  let Γ₂ : AtlasBundlePresentation AT' := Classical.choice (nonempty_atlasBundlePresentation AT')
  let Γ₃ : AtlasBundlePresentation AU' := Classical.choice (nonempty_atlasBundlePresentation AU')
  have h := hfour Γ₀ Γ₁ Γ₂ Γ₃ l₀ l₁ l₂ l₃ d₀ d₁ c₀ c₁
    modelD₀ modelD₁ modelC₀ modelC₁ model₀ model₁ model₂ model₃
    hl₀ hl₁ hl₂ hl₃ hp₀ hp₁ hp₂ hp₃ hg₀ hg₁ hgD₀ hgD₁ H₀a hH₀ H₁a hH₁
    R₀₀ R₁₁ R₁₀ R₀₁ hgraph₀₀ hgraph₁₁ hgraph₁₀ hgraph₀₁
  obtain ⟨hr₀₀, hr₁₀, hr₀₁, hr₁₁, hf₀₀, hf₁₀, hf₀₁, hf₁₁⟩ :=
    HasFourJointGreenKernelData.range_finite h
  exact ⟨h, hRange hr₀₀ hr₁₀ hr₀₁ hr₁₁ hf₀₀ hf₁₀ hf₀₁ hf₁₁⟩

/-- The exact coefficient and graded-kernel conclusions over the prescribed native models. -/
def NativeGradedCoefficientKernelConclusion {n m : ℕ}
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
    (rank₀ rank₁ rank₂ rank₃ : ℕ) :
    NativeGradedKernelModelConclusion η AT AU AT' AU' rank₀ rank₁ rank₂ rank₃ :=
  NativeGradedKernelModelConclusion.ofFourJointComparison η AT AU AT' AU'
    rank₀ rank₁ rank₂ rank₃
    (HasNativeGradedCoefficientGreenRealization μ η AT AU AT' AU' AC AC' AK₀ AK₁
      V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
      rankC₀ rankC₁ rankD₀ rankD₁ gramC₀ gramC₁ gramD₀ gramD₁
      (rank₀ := rank₀) (rank₁ := rank₁) (rank₂ := rank₂) (rank₃ := rank₃))

/-- The common four-joint comparison extends to the complete graded coefficient conclusion. -/
theorem HasFourJointGreenMetricComparison.toGradedKernelCompletion {n m : ℕ}
    {Base Total Evaluation EvaluationPlus : Type*}
    [TopologicalSpace Base] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Base]
    [IsManifold (𝓡 n) ∞ Base] [T2Space Base] [SecondCountableTopology Base] [CompactSpace Base]
    [MeasurableSpace Base] [BorelSpace Base]
    [TopologicalSpace Total] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold (𝓡 m) ∞ Total] [T2Space Total] [SecondCountableTopology Total] [CompactSpace Total]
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
    {H : AT'.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {H₀ : AT.smoothSections →ₗ[ℂ] AU.smoothSections}
    {V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections}
    {V' : AU.smoothSections →ₗ[ℂ] AU'.smoothSections}
    {Va : AT'.smoothSections →ₗ[ℂ] AT.smoothSections}
    {Va' : AU'.smoothSections →ₗ[ℂ] AU.smoothSections}
    {Pc : AtlasPseudodifferentialOperator AC AC' 1}
    {Pcp : AtlasPseudodifferentialOperator AK₀ AK₁ 1}
    {paired₀ : ContinuousHermitianMetric F₀ → Prop} {paired₁ : ContinuousHermitianMetric F₁ → Prop}
    {paired₂ : ContinuousHermitianMetric F₂ → Prop} {paired₃ : ContinuousHermitianMetric F₃ → Prop}
    {gram₀ : ContinuousHermitianMetric C₀ → Prop} {gram₁ : ContinuousHermitianMetric C₁ → Prop}
    {gramD₀ : ContinuousHermitianMetric D₀ → Prop} {gramD₁ : ContinuousHermitianMetric D₁ → Prop}
    {eval : Evaluation → Prop}
    {eval₀ : Evaluation → AtlasCoefficientKernelEquiv AC AT' AT Va → Prop}
    {eval₁ : Evaluation → AtlasCoefficientKernelEquiv AC' AU' AU Va' → Prop}
    {evalPlus : EvaluationPlus → Prop}
    {evalPlus₀ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₀ AT AT' V → Prop}
    {evalPlus₁ : EvaluationPlus → AtlasCoefficientKernelEquiv AK₁ AU AU' V' → Prop}
    {rankC₀ rankC₁ rankD₀ rankD₁ rank₀ rank₁ rank₂ rank₃ : ℕ}
    (hfour : HasFourJointGreenMetricComparison μ η AT AU AT' AU' AC AC' AK₀ AK₁
      H H₀ V V' Va Va' Pc Pcp paired₀ paired₁ paired₂ paired₃ gram₀ gram₁ gramD₀ gramD₁
      eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁)
    (hmodels : HasGradedCoefficientMetricModels AC AC' AK₀ AK₁
      rankC₀ rankC₁ rankD₀ rankD₁ gram₀ gram₁ gramD₀ gramD₁ (fun _ _ _ _ _ _ _ _ ↦ True)) :
    HasNativeGradedKernelModelContinuation η AT AU AT' AU' paired₀ paired₁ paired₂ paired₃
      rank₀ rank₁ rank₂ rank₃ H₀ H V V' Va Va'
      (NativeGradedCoefficientKernelConclusion μ η AT AU AT' AU' AC AC' AK₀ AK₁
        V V' Va Va' Pc Pcp eval eval₀ eval₁ evalPlus evalPlus₀ evalPlus₁
        rankC₀ rankC₁ rankD₀ rankD₁ gram₀ gram₁ gramD₀ gramD₁ rank₀ rank₁ rank₂ rank₃) := by
  intro l₀ l₁ l₂ l₃ model₀ model₁ model₂ model₃ hl₀ hl₁ hl₂ hl₃ hp₀ hp₁ hp₂ hp₃
  delta NativeGradedKernelContinuation
  intro N₀ N₁ N₂ N₃ k₀ k₁ k₂ k₃
  let := modelTopology (EuclideanSpace ℂ (Fin N₀.rank)) N₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁.rank)) N₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₂.rank)) N₂.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₃.rank)) N₃.Fiber
  intro S₀ i₀ S₁ i₁ S₂ i₂ S₃ i₃ X₀ X₁ Y₀ Y₁ Even Odd
    H₀a H₁a hH₀ hH₁ R₀ R₁ R₁₀ R₀₁ L La hgraph₀ hgraph₁ hgraph₁₀ hgraph₀₁ hRange
  simp only [NativeGradedCoefficientKernelConclusion,
    NativeGradedKernelModelConclusion.ofFourJointComparison,
    HasNativeGradedCoefficientGreenRealization, HasGradedCoefficientMetricModels]
  obtain ⟨d₀, d₁, c₀, c₁, nativeD₀, nativeD₁, nativeC₀, nativeC₁,
    hd₀, hd₁, hc₀, hc₁, hgramC₀, hgramC₁, hgramD₀, hgramD₁, _⟩ := hmodels
  refine ⟨d₀, d₁, c₀, c₁, nativeD₀, nativeD₁, nativeC₀, nativeC₁,
    hd₀, hd₁, hc₀, hc₁, hgramC₀, hgramC₁, hgramD₀, hgramD₁, ?_⟩
  exact HasFourJointGreenMetricComparison.with_range_conclusion (hfour := hfour)
    (modelD₀ := nativeD₀.toGreen) (modelD₁ := nativeD₁.toGreen)
    (modelC₀ := nativeC₀.toGreen) (modelC₁ := nativeC₁.toGreen)
    (model₀ := model₀.toGreen) (model₁ := model₁.toGreen)
    (model₂ := model₂.toGreen) (model₃ := model₃.toGreen)
    (H₀a := H₀a) (H₁a := H₁a) (R₀₀ := R₀) (R₁₁ := R₁) (R₁₀ := R₁₀) (R₀₁ := R₀₁)
    hl₀ hl₁ hl₂ hl₃ hp₀ hp₁ hp₂ hp₃ hgramC₀ hgramC₁ hgramD₀ hgramD₁
    hH₀ hH₁ hgraph₀ hgraph₁ hgraph₁₀ hgraph₀₁ hRange

end AtiyahSinger
