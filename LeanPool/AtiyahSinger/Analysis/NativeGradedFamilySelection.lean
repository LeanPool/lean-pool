/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffFactorsHomogeneous
public import LeanPool.AtiyahSinger.Analysis.AssociatedExactAdjointLocalization
public import LeanPool.AtiyahSinger.Analysis.AssociatedJointReverseBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCommonBasePartition
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCutoffSymbolIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGradedIndexCore
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexInputs
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalNativeRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorResidualSmoothing
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSobolevExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedVerticalCutoffFactor
public import LeanPool.AtiyahSinger.Analysis.AtlasHomogeneousSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePairedLimit
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.AtlasQuantization
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolCovariance
public import LeanPool.AtiyahSinger.Analysis.EquivariantPseudodifferentialOperator
public import LeanPool.AtiyahSinger.Analysis.FiniteRegularizationNormBounds
public import LeanPool.AtiyahSinger.Analysis.FullSymbolParametrix
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricPseudodifferentialAdjoint
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricSymbol
public import LeanPool.AtiyahSinger.Analysis.LinearModelAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.NativeGradedApproximationIndex
public import LeanPool.AtiyahSinger.Analysis.NativeGradedSobolevCoordinates
public import LeanPool.AtiyahSinger.Analysis.NativeGradedTensorFamily
public import LeanPool.AtiyahSinger.Analysis.SobolevAdjointCoordinateIndex
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePresentationFrame
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The native graded family and its fixed sum models

The sum and presentation data retain the same operator family, adjoint, and full symbol.
-/

@[expose] public noncomputable section

section AuxiliaryNativeSumsGeneric

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct Topology

attribute [local instance] sumTopology


variable {n : ℕ} {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsSmoothPositiveMeasure (n := n) μ]
  (N₀₀ N₁₀ N₀₁ N₁₁ : SmoothFiniteComplexBundle (n := n) M)
  (E₀ E₁ F₀ F₁ : M → Type*)
  [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℂ (E₀ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, AddCommGroup (F₀ x)] [∀ x, Module ℂ (F₀ x)]
  [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
  [∀ x, FiniteDimensional ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₁ x)]
  [∀ x, FiniteDimensional ℂ (F₀ x)] [∀ x, FiniteDimensional ℂ (F₁ x)]

variable
  (e₀₀ : ∀ x, (E₀ x ⊗[ℂ] F₀ x) ≃ₗ[ℂ] N₀₀.Fiber x)
  (e₁₀ : ∀ x, (E₁ x ⊗[ℂ] F₀ x) ≃ₗ[ℂ] N₁₀.Fiber x)
  (e₀₁ : ∀ x, (E₀ x ⊗[ℂ] F₁ x) ≃ₗ[ℂ] N₀₁.Fiber x)
  (e₁₁ : ∀ x, (E₁ x ⊗[ℂ] F₁ x) ≃ₗ[ℂ] N₁₁.Fiber x)
  (k₀₀ : SmoothHermitianMetric (n := n) (r := N₀₀.rank) N₀₀.Fiber)
  (k₁₀ : SmoothHermitianMetric (n := n) (r := N₁₀.rank) N₁₀.Fiber)
  (k₀₁ : SmoothHermitianMetric (n := n) (r := N₀₁.rank) N₀₁.Fiber)
  (k₁₁ : SmoothHermitianMetric (n := n) (r := N₁₁.rank) N₁₁.Fiber)
  (c₀ : ∀ x, InnerProductSpace.Core ℂ (E₀ x))
  (c₁ : ∀ x, InnerProductSpace.Core ℂ (E₁ x))
  (d₀ : ∀ x, InnerProductSpace.Core ℂ (F₀ x))
  (d₁ : ∀ x, InnerProductSpace.Core ℂ (F₁ x))
  (hk₁₀ : ∀ x u v a b, k₁₀.pairing x (e₁₀ x (u ⊗ₜ[ℂ] a))
    (e₁₀ x (v ⊗ₜ[ℂ] b)) = (c₁ x).inner u v * (d₀ x).inner a b)
  (hk₀₁ : ∀ x u v a b, k₀₁.pairing x (e₀₁ x (u ⊗ₜ[ℂ] a))
    (e₀₁ x (v ⊗ₜ[ℂ] b)) = (c₀ x).inner u v * (d₁ x).inner a b)
  (hk₁₁ : ∀ x u v a b, k₁₁.pairing x (e₁₁ x (u ⊗ₜ[ℂ] a))
    (e₁₁ x (v ⊗ₜ[ℂ] b)) = (c₁ x).inner u v * (d₁ x).inner a b)
  (U₀Family : ι → PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₁₀.rank)
    N₀₀.Fiber N₁₀.Fiber μ 1)
  (U₁Family : ι → PseudodifferentialOperator (n := n) (r := N₀₁.rank) (q := N₁₁.rank)
    N₀₁.Fiber N₁₁.Fiber μ 1)
  (V₀Family : ι → PseudodifferentialOperator (n := n) (r := N₀₀.rank) (q := N₀₁.rank)
    N₀₀.Fiber N₀₁.Fiber μ 1)
  (V₁Family : ι → PseudodifferentialOperator (n := n) (r := N₁₀.rank) (q := N₁₁.rank)
    N₁₀.Fiber N₁₁.Fiber μ 1)
  (a₀Family : ι → globalSymbolSpace (n := n) (r := N₀₀.rank) (q := N₁₀.rank)
    N₀₀.Fiber N₁₀.Fiber 1)
  (a₁Family : ι → globalSymbolSpace (n := n) (r := N₀₁.rank) (q := N₁₁.rank)
    N₀₁.Fiber N₁₁.Fiber 1)
  (b₀Family : ι → globalSymbolSpace (n := n) (r := N₀₀.rank) (q := N₀₁.rank)
    N₀₀.Fiber N₀₁.Fiber 1)
  (b₁Family : ι → globalSymbolSpace (n := n) (r := N₁₀.rank) (q := N₁₁.rank)
    N₁₀.Fiber N₁₁.Fiber 1)
  (ha₀ : ∀ t, (U₀Family t).principalSymbol =
    globalPrincipalSymbolClass N₀₀.Fiber N₁₀.Fiber 1 (a₀Family t))
  (ha₁ : ∀ t, (U₁Family t).principalSymbol =
    globalPrincipalSymbolClass N₀₁.Fiber N₁₁.Fiber 1 (a₁Family t))
  (hb₀ : ∀ t, (V₀Family t).principalSymbol =
    globalPrincipalSymbolClass N₀₀.Fiber N₀₁.Fiber 1 (b₀Family t))
  (hb₁ : ∀ t, (V₁Family t).principalSymbol =
    globalPrincipalSymbolClass N₁₀.Fiber N₁₁.Fiber 1 (b₁Family t))
  (pfFamily : ι → ∀ x, CotangentFiber (n := n) x → E₀ x →ₗ[ℂ] E₁ x)
  (qfFamily : ι → ∀ x, CotangentFiber (n := n) x → F₀ x →ₗ[ℂ] F₁ x)
  (ha₀tensor : ∀ t x ξ u v, (a₀Family t).val x ξ (e₀₀ x (u ⊗ₜ[ℂ] v)) =
    e₁₀ x (pfFamily t x ξ u ⊗ₜ[ℂ] v))
  (ha₁tensor : ∀ t x ξ u v, (a₁Family t).val x ξ (e₀₁ x (u ⊗ₜ[ℂ] v)) =
    e₁₁ x (pfFamily t x ξ u ⊗ₜ[ℂ] v))
  (hb₀tensor : ∀ t x ξ u v, (b₀Family t).val x ξ (e₀₀ x (u ⊗ₜ[ℂ] v)) =
    e₀₁ x (u ⊗ₜ[ℂ] qfFamily t x ξ v))
  (hb₁tensor : ∀ t x ξ u v, (b₁Family t).val x ξ (e₁₀ x (u ⊗ₜ[ℂ] v)) =
    e₁₁ x (u ⊗ₜ[ℂ] qfFamily t x ξ v))

/-- Raw native sums and the common family, without graph or index certificates. -/
structure NativeGradedFamilySelection where
  /-- The selected even native sum. -/
  nativePlus : SmoothFiniteComplexBundle (n := n) M
  /-- The selected odd native sum. -/
  nativeMinus : SmoothFiniteComplexBundle (n := n) M
  /-- The specified even sum isomorphism. -/
  sumPlus :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    Iso (N₀₀.Fiber ×ᵇ N₁₁.Fiber) nativePlus.Fiber
  /-- The specified odd sum isomorphism. -/
  sumMinus :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    Iso (N₁₀.Fiber ×ᵇ N₀₁.Fiber) nativeMinus.Fiber
  /-- Smoothness of the specified summand inclusion. -/
  plus₀_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    IsSmoothBundleMap (n := n) (r := N₀₀.rank) (q := nativePlus.rank)
      (fun z ↦ (sumPlus.linearEquiv z).toLinearMap.comp
        (LinearMap.inl ℂ (N₀₀.Fiber z) (N₁₁.Fiber z)))
  /-- Smoothness of the specified summand inclusion. -/
  plus₁_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    IsSmoothBundleMap (n := n) (r := N₁₁.rank) (q := nativePlus.rank)
      (fun z ↦ (sumPlus.linearEquiv z).toLinearMap.comp
        (LinearMap.inr ℂ (N₀₀.Fiber z) (N₁₁.Fiber z)))
  /-- Smoothness of the specified summand inclusion. -/
  minus₀_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    IsSmoothBundleMap (n := n) (r := N₁₀.rank) (q := nativeMinus.rank)
      (fun z ↦ (sumMinus.linearEquiv z).toLinearMap.comp
        (LinearMap.inl ℂ (N₁₀.Fiber z) (N₀₁.Fiber z)))
  /-- Smoothness of the specified summand inclusion. -/
  minus₁_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    IsSmoothBundleMap (n := n) (r := N₀₁.rank) (q := nativeMinus.rank)
      (fun z ↦ (sumMinus.linearEquiv z).toLinearMap.comp
        (LinearMap.inr ℂ (N₁₀.Fiber z) (N₀₁.Fiber z)))
  /-- The metric used by the literal formal adjoint. -/
  metricPlus : SmoothHermitianMetric (n := n) (r := nativePlus.rank) nativePlus.Fiber
  /-- The metric used by the literal formal adjoint. -/
  metricMinus : SmoothHermitianMetric (n := n) (r := nativeMinus.rank) nativeMinus.Fiber
  /-- The selected presentation of this native sum. -/
  presentationPlus : SmoothBundlePresentation (n := n) (r := nativePlus.rank) nativePlus.Fiber
  /-- The selected presentation of this native sum. -/
  presentationMinus : SmoothBundlePresentation (n := n) (r := nativeMinus.rank) nativeMinus.Fiber
  /-- The two fixed native corner presentations. -/
  cornerPresentationsPlus :
    let bundles : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₀₀, N₁₁]
    ∀ i, SmoothBundlePresentation (n := n) (r := (bundles i).rank) (bundles i).Fiber
  /-- The two fixed native corner presentations. -/
  cornerPresentationsMinus :
    let bundles : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₁₀, N₀₁]
    ∀ i, SmoothBundlePresentation (n := n) (r := (bundles i).rank) (bundles i).Fiber
  /-- The single cutoff family used by both adjacent comparisons. -/
  cutoffFamily : ι → PseudodifferentialOperator (n := n)
    (r := nativePlus.rank) (q := nativeMinus.rank) nativePlus.Fiber nativeMinus.Fiber μ 1
  /-- The actual signed blocks of the selected family. -/
  cutoff_blocks :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    let Φ := smoothSectionSumEquiv sumPlus.linearEquiv plus₀_smooth plus₁_smooth
    let Ψ := smoothSectionSumEquiv sumMinus.linearEquiv minus₀_smooth minus₁_smooth
    ∀ t u v, (cutoffFamily t).toLinearMap (Φ (u, v)) =
      Ψ ((U₀Family t).toLinearMap u -
          ((V₁Family t).metricFormalAdjoint k₁₀ k₁₁).toLinearMap v,
        (V₀Family t).toLinearMap u +
          ((U₁Family t).metricFormalAdjoint k₀₁ k₁₁).toLinearMap v)
  /-- The signed blocks of the literal metric adjoint. -/
  adjoint_cutoff_blocks :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    let Φ := smoothSectionSumEquiv sumPlus.linearEquiv plus₀_smooth plus₁_smooth
    let Ψ := smoothSectionSumEquiv sumMinus.linearEquiv minus₀_smooth minus₁_smooth
    ∀ t u v, ((cutoffFamily t).metricFormalAdjoint metricPlus metricMinus).toLinearMap
        (Ψ (u, v)) =
      Φ (((U₀Family t).metricFormalAdjoint k₀₀ k₁₀).toLinearMap u +
          ((V₀Family t).metricFormalAdjoint k₀₀ k₀₁).toLinearMap v,
        -(V₁Family t).toLinearMap u + (U₁Family t).toLinearMap v)
  /-- The reciprocal principal symbol of this same cutoff. -/
  cutoff_symbol :
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativePlus.rank)) nativePlus.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin nativeMinus.rank)) nativeMinus.Fiber
    ∀ t,
    ∃ (pi : ∀ z, CotangentFiber (n := n) z → E₁ z →ₗ[ℂ] E₀ z)
      (qi : ∀ z, CotangentFiber (n := n) z → F₁ z →ₗ[ℂ] F₀ z),
      (∀ z ξ u v, (c₁ z).inner (pfFamily t z ξ u) v = (c₀ z).inner u (pi z ξ v)) ∧
      (∀ z ξ u v, (d₁ z).inner (qfFamily t z ξ u) v = (d₀ z).inner u (qi z ξ v)) ∧
      ∃ qK : globalSymbolSpace (n := n)
          (r := nativePlus.rank) (q := nativeMinus.rank) nativePlus.Fiber nativeMinus.Fiber 1,
        (cutoffFamily t).principalSymbol =
          globalPrincipalSymbolClass nativePlus.Fiber nativeMinus.Fiber 1 qK ∧
        ∀ z ξ (u : E₀ z ⊗[ℂ] F₀ z) (v : E₁ z ⊗[ℂ] F₁ z),
          let w := reciprocalTensorSymbol (pfFamily t z ξ) (pi z ξ) (qfFamily t z ξ) (qi z ξ) (u, v)
          qK.val z ξ (sumPlus.linearEquiv z
            (e₀₀ z u, e₁₁ z v)) =
              sumMinus.linearEquiv z (e₁₀ z w.1, e₀₁ z w.2)

include hk₁₀ hk₀₁ hk₁₁ ha₀ ha₁ hb₀ hb₁ ha₀tensor ha₁tensor hb₀tensor hb₁tensor in
/-- Select the common sums and family from the existing tensor-family construction. -/
theorem nonempty_nativeGradedFamilySelection :
    Nonempty (NativeGradedFamilySelection (μ := μ)
      («N₀₀» := N₀₀) («N₁₀» := N₁₀) («N₀₁» := N₀₁)
      («N₁₁» := N₁₁) (E₀ := E₀) (E₁ := E₁)
      (F₀ := F₀) (F₁ := F₁) («e₀₀» := e₀₀)
      («e₁₀» := e₁₀) («e₀₁» := e₀₁) («e₁₁» := e₁₁)
      («k₀₀» := k₀₀) («k₁₀» := k₁₀) («k₀₁» := k₀₁)
      («k₁₁» := k₁₁) («c₀» := c₀) («c₁» := c₁)
      («d₀» := d₀) («d₁» := d₁) (U₀Family := U₀Family)
      (U₁Family := U₁Family) (V₀Family := V₀Family) (V₁Family := V₁Family)
      («pfFamily» := pfFamily) («qfFamily» := qfFamily)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₀.rank)) N₀₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₀.rank)) N₁₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₀₁.rank)) N₀₁.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N₁₁.rank)) N₁₁.Fiber
  have hFamily := exists_native_graded_family_of_tensor_symbols
    N₀₀ N₁₀ N₀₁ N₁₁ E₀ E₁ F₀ F₁ e₀₀ e₁₀ e₀₁ e₁₁
    k₀₀ k₁₀ k₀₁ k₁₁ c₀ c₁ d₀ d₁ hk₁₀ hk₀₁ hk₁₁
    U₀Family U₁Family V₀Family V₁Family a₀Family a₁Family b₀Family b₁Family
    ha₀ ha₁ hb₀ hb₁ pfFamily qfFamily ha₀tensor ha₁tensor hb₀tensor hb₁tensor
  obtain ⟨Nplus, Nminus, _hNplus, _hNminus, hSums⟩ := hFamily
  let := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  obtain ⟨ePlus, eMinus, hPlus₀, hPlus₁, hMinus₀, hMinus₁, kPlus, kMinus,
    _hkPlus, _hkMinus, hFixed⟩ := hSums
  let AA : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₀₀, N₁₁]
  let BB : Fin 2 → SmoothFiniteComplexBundle (n := n) M := ![N₁₀, N₀₁]
  let DD (i : Fin 2) : SmoothBundlePresentation (n := n)
      (r := (AA i).rank) (AA i).Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation (AA i).Fiber)
  let HH (i : Fin 2) : SmoothBundlePresentation (n := n)
      (r := (BB i).rank) (BB i).Fiber :=
    Classical.choice (nonempty_smoothBundlePresentation (BB i).Fiber)
  obtain ⟨Dplus⟩ := nonempty_smoothBundlePresentation (n := n) (r := Nplus.rank) Nplus.Fiber
  obtain ⟨Dminus⟩ := nonempty_smoothBundlePresentation (n := n) (r := Nminus.rank) Nminus.Fiber
  -- Presentations are fixed before the family is selected, for every parameter together.
  have hAt (t : ι) := hFixed DD HH Dplus Dminus t
  let family (t : ι) : PseudodifferentialOperator (n := n)
      (r := Nplus.rank) (q := Nminus.rank) Nplus.Fiber Nminus.Fiber μ 1 := (hAt t).choose
  exact ⟨{
    nativePlus := Nplus
    nativeMinus := Nminus
    sumPlus := ePlus
    sumMinus := eMinus
    plus₀_smooth := hPlus₀
    plus₁_smooth := hPlus₁
    minus₀_smooth := hMinus₀
    minus₁_smooth := hMinus₁
    metricPlus := kPlus
    metricMinus := kMinus
    presentationPlus := Dplus
    presentationMinus := Dminus
    cornerPresentationsPlus := DD
    cornerPresentationsMinus := HH
    cutoffFamily := family
    cutoff_blocks := fun t ↦ (hAt t).choose_spec.1
    adjoint_cutoff_blocks := fun t ↦ (hAt t).choose_spec.2.1
    cutoff_symbol := fun t ↦ (hAt t).choose_spec.2.2.2 }⟩

end AtiyahSinger

end AuxiliaryNativeSumsGeneric
