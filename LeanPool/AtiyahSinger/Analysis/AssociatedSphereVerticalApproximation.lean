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
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereVerticalAtlasApproximation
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
# Native vertical approximation for the associated sphere

The original vertical operator, supported residuals, and two Sobolev bounds use one cutoff
  parameter.
-/

@[expose] public noncomputable section

section AuxiliaryVerticalApproximation

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere lieGroup_orthogonalGroup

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
  [T2Space B]

local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ

variable [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

/-- One native family, with its prescribed natural symbol and two Sobolev estimates. -/
def HasNativeVerticalApproximation {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source)
    (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Si : AT.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := N.rank) N.Fiber)
    (So : AT'.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := N'.rank) N'.Fiber)
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (symbolAgreement : ({ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := m) (r := N.rank) (q := N'.rank) N.Fiber N'.Fiber 1) → Prop) : Prop :=
  ∃ (Cp Cn : ℝ)
    (K : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → PseudodifferentialOperator N.Fiber N'.Fiber η 1)
    (p : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → globalSymbolSpace N.Fiber N'.Fiber 1)
    (W : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (WR : kGlobal.L2SectionSpace η →L[ℂ] kGlobal'.L2SectionSpace η),
    0 ≤ Cp ∧ 0 ≤ Cn ∧
    (∀ ε, (K ε).principalSymbol = globalPrincipalSymbolClass N.Fiber N'.Fiber 1 (p ε)) ∧
    symbolAgreement p ∧
    (∀ u, WR (kGlobal.smoothToL2 η (Si u)) = kGlobal'.smoothToL2 η (So (W u))) ∧
    (∀ ε u, ‖Lo.smoothToSobolev 0 (So.symm ((K ε).toLinearMap (Si u)) - V u + W u)‖ ≤
      Cp * ε.val * ‖Li.smoothToSobolev 1 u‖) ∧
    (∀ ε u, ‖Lo.smoothToSobolev (-1) (So.symm ((K ε).toLinearMap (Si u)) - V u + W u)‖ ≤
      Cn * ε.val * ‖Li.smoothToSobolev 0 u‖)

private theorem HasNativeVerticalApproximation.of_atlas_bounds
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source)
    (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η]
    (Si : AT.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := N.rank) N.Fiber)
    (So : AT'.smoothSections ≃ₗ[ℂ] smoothSections (n := m) (r := N'.rank) N'.Fiber)
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (symbolAgreement : ({ε : ℝ // 0 < ε ∧ ε ≤ 1} →
      globalSymbolSpace (n := m) (r := N.rank) (q := N'.rank) N.Fiber N'.Fiber 1) → Prop)
    (Cp Cn : ℝ) (hCp : 0 ≤ Cp) (hCn : 0 ≤ Cn)
    (K : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → PseudodifferentialOperator N.Fiber N'.Fiber η 1)
    (p : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → globalSymbolSpace N.Fiber N'.Fiber 1)
    (W : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (WR : kGlobal.L2SectionSpace η →L[ℂ] kGlobal'.L2SectionSpace η)
    (hPrincipal : ∀ ε, (K ε).principalSymbol = globalPrincipalSymbolClass N.Fiber N'.Fiber 1 (p ε))
    (hSymbol : symbolAgreement p)
    (hResidual : ∀ u, WR (kGlobal.smoothToL2 η (Si u)) = kGlobal'.smoothToL2 η (So (W u)))
    (Pat : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (hConjugacy : ∀ ε u, So.symm ((K ε).toLinearMap (Si u)) = Pat ε u)
    (hPositive : ∀ ε u, ‖Lo.smoothToSobolev 0 (Pat ε u - V u + W u)‖ ≤
      Cp * ε.val * ‖Li.smoothToSobolev 1 u‖)
    (hNegative : ∀ ε u, ‖Lo.smoothToSobolev (-1) (Pat ε u - V u + W u)‖ ≤
      Cn * ε.val * ‖Li.smoothToSobolev 0 u‖) :
    HasNativeVerticalApproximation AT AT' Li Lo N N' kGlobal kGlobal' η Si So V
      symbolAgreement := by
  refine ⟨Cp, Cn, K, p, W, WR, hCp, hCn, hPrincipal, hSymbol, hResidual, ?_, ?_⟩
  · intro ε u
    exact (congrArg (fun w ↦ ‖Lo.smoothToSobolev 0 (w - V u + W u)‖)
      (hConjugacy ε u)).le.trans (hPositive ε u)
  · intro ε u
    exact (congrArg (fun w ↦ ‖Lo.smoothToSobolev (-1) (w - V u + W u)‖)
      (hConjugacy ε u)).le.trans (hNegative ε u)

private theorem exists_native_vertical_conjugate_family {m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source)
    (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Pat : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → AtlasPseudodifferentialOperator AT AT' 1)
    (pAt : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → atlasGlobalSymbolSpace AT AT' 1)
    (hPrincipal : ∀ ε, (Pat ε).principalSymbol = atlasGlobalPrincipalSymbolClass AT AT' 1 (pAt ε))
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η] :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
    let B₀ := nativeSmoothComplexBundleAtlas (n := m) (r := N.rank) N.Fiber
    let B₁ := nativeSmoothComplexBundleAtlas (n := m) (r := N'.rank) N'.Fiber
    ∀ (e : Iso Source N.Fiber) (e' : Iso Target N'.Fiber)
      (he : IsSmoothAtlasBundleMap AT B₀ e.toHom.linearMap)
      (hi : IsSmoothAtlasBundleMap B₀ AT e.symm.toHom.linearMap)
      (he' : IsSmoothAtlasBundleMap AT' B₁ e'.toHom.linearMap)
      (hi' : IsSmoothAtlasBundleMap B₁ AT' e'.symm.toHom.linearMap),
      let Si := (atlasSmoothSectionEquiv AT B₀ e he hi).trans
        (nativeSmoothSectionLinearEquiv (n := m) (r := N.rank) N.Fiber)
      let So := (atlasSmoothSectionEquiv AT' B₁ e' he' hi').trans
        (nativeSmoothSectionLinearEquiv (n := m) (r := N'.rank) N'.Fiber)
      ∃ (p : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → globalSymbolSpace N.Fiber N'.Fiber 1)
        (K : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → PseudodifferentialOperator N.Fiber N'.Fiber η 1),
        (∀ ε, (K ε).principalSymbol = globalPrincipalSymbolClass N.Fiber N'.Fiber 1 (p ε)) ∧
        (∀ ε u, So.symm ((K ε).toLinearMap (Si u)) = (Pat ε).toLinearMap u) ∧
        ∀ ε z ξ w, (p ε).val z ξ (e.linearEquiv z w) = e'.linearEquiv z ((pAt ε).val z ξ w) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro B₀ B₁ e e' he hi he' hi' Si So
  let Eps := {ε : ℝ // 0 < ε ∧ ε ≤ 1}
  have hNative (ε : Eps) := (Pat ε).exists_native_conjugate_principalSymbol (μ := η)
    (pAt ε) (hPrincipal ε) N N' e e' he hi he' hi'
  let p (ε : Eps) : globalSymbolSpace N.Fiber N'.Fiber 1 := (hNative ε).choose
  let K (ε : Eps) : PseudodifferentialOperator N.Fiber N'.Fiber η 1 :=
    (hNative ε).choose_spec.choose
  refine ⟨p, K, fun ε ↦ (hNative ε).choose_spec.choose_spec.2.2.1, ?_, ?_⟩
  · intro ε u
    have hvalue := LinearMap.congr_fun (hNative ε).choose_spec.choose_spec.2.1 (Si u)
    change (K ε).toLinearMap (Si u) = So ((Pat ε).toLinearMap (Si.symm (Si u))) at hvalue
    exact (congrArg So.symm hvalue).trans ((So.symm_apply_apply _).trans
      (congrArg (Pat ε).toLinearMap (Si.symm_apply_apply u)))
  · intro ε z ξ w
    have hvalue := LinearMap.congr_fun ((hNative ε).choose_spec.choose_spec.1 z ξ)
      (e.linearEquiv z w)
    change (p ε).val z ξ (e.linearEquiv z w) =
      e'.linearEquiv z ((pAt ε).val z ξ ((e.linearEquiv z).symm (e.linearEquiv z w))) at hvalue
    exact hvalue.trans (congrArg (fun a ↦ e'.linearEquiv z ((pAt ε).val z ξ a))
      ((e.linearEquiv z).symm_apply_apply w))

private theorem HasNativeVerticalApproximation.of_atlas
    {m : ℕ} {M Index : Type*} [Fintype Index] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {Source Target : M → Type*}
    [∀ z, AddCommGroup (Source z)] [∀ z, Module ℂ (Source z)]
    [∀ z, AddCommGroup (Target z)] [∀ z, Module ℂ (Target z)]
    [TopologicalSpace (TotalSpace Unit Source)] [TopologicalSpace (TotalSpace Unit Target)]
    (AT : SmoothComplexBundleAtlas (n := m) Source) (AT' : SmoothComplexBundleAtlas (n := m) Target)
    (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
    (V : AT.smoothSections →ₗ[ℂ] AT'.smoothSections)
    (formula : ℝ → ∀ z : M, CotangentFiber (n := m) z → Source z →ₗ[ℂ] Target z)
    (residualSupport residualValue : Index → AT.smoothSections → AT'.smoothSections → Prop)
    (hAtlas : HasAtlasVerticalApproximation Li Lo V formula residualSupport residualValue)
    (l : ContinuousHermitianMetric Source) (l' : ContinuousHermitianMetric Target)
    (residualProvider : ∀ Wj : Index → AT.smoothSections →ₗ[ℂ] AT'.smoothSections,
      (∀ j u, residualSupport j u (Wj j u)) → (∀ j u, residualValue j u (Wj j u)) →
      HasNativeResidualPairedSmoothing AT AT' l l' (∑ j, Wj j))
    (N N' : SmoothFiniteComplexBundle (n := m) M)
    (kGlobal : SmoothHermitianMetric (n := m) (r := N.rank) N.Fiber)
    (kGlobal' : SmoothHermitianMetric (n := m) (r := N'.rank) N'.Fiber)
    (η : Measure M) [IsSmoothPositiveMeasure (n := m) η] :
    letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
    let B₀ := nativeSmoothComplexBundleAtlas (n := m) (r := N.rank) N.Fiber
    let B₁ := nativeSmoothComplexBundleAtlas (n := m) (r := N'.rank) N'.Fiber
    ∀ (e : Iso Source N.Fiber) (e' : Iso Target N'.Fiber)
      (he : IsSmoothAtlasBundleMap AT B₀ e.toHom.linearMap)
      (hi : IsSmoothAtlasBundleMap B₀ AT e.symm.toHom.linearMap)
      (he' : IsSmoothAtlasBundleMap AT' B₁ e'.toHom.linearMap)
      (hi' : IsSmoothAtlasBundleMap B₁ AT' e'.symm.toHom.linearMap),
      (∀ z v w, kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
        (l.toCore z).inner v w) →
      (∀ z v w, kGlobal'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) =
        (l'.toCore z).inner v w) →
      let Si := (atlasSmoothSectionEquiv AT B₀ e he hi).trans
        (nativeSmoothSectionLinearEquiv N.Fiber)
      let So := (atlasSmoothSectionEquiv AT' B₁ e' he' hi').trans
        (nativeSmoothSectionLinearEquiv N'.Fiber)
      ∀ (symbolAgreement : ({ε : ℝ // 0 < ε ∧ ε ≤ 1} →
        globalSymbolSpace N.Fiber N'.Fiber 1) → Prop),
        (∀ p, (∀ ε z ξ w, (p ε).val z ξ (e.linearEquiv z w) =
          e'.linearEquiv z (formula ε.val z ξ w)) → symbolAgreement p) →
        HasNativeVerticalApproximation AT AT' Li Lo N N' kGlobal kGlobal' η Si So V
          symbolAgreement := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro B₀ B₁ e e' he hi he' hi' hpair hpair' Si So symbolAgreement transfer
  obtain ⟨Cp, Cn, Pat, pAt, Wj, hCp, hCn, hSupport, hValue, hPrincipal, hFormula,
    hPositive, hNegative⟩ := hAtlas
  obtain ⟨p, K, hNativePrincipal, hPa, hSquare⟩ :=
    exists_native_vertical_conjugate_family AT AT' Pat pAt hPrincipal N N' η e e' he hi he' hi'
  have hResidual := residualProvider Wj hSupport hValue N N' kGlobal kGlobal' η
    e he hi e' he' hi' hpair hpair'
  have hSymbol : symbolAgreement p := transfer p fun ε z ξ w ↦
    (hSquare ε z ξ w).trans (congrArg (e'.linearEquiv z) (LinearMap.congr_fun (hFormula ε z ξ) w))
  exact HasNativeVerticalApproximation.of_atlas_bounds AT AT' Li Lo N N' kGlobal kGlobal'
    η Si So V symbolAgreement Cp Cn hCp hCn K p (∑ j, Wj j) hResidual.choose
    hNativePrincipal hSymbol hResidual.choose_spec.1 (fun ε ↦ (Pat ε).toLinearMap)
    hPa hPositive hNegative

/-- The native vertical approximation over the prescribed sphere and base presentations. -/
def HasAssociatedSphereVerticalNativeApproximation
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := F.rank) F.Fiber
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := F'.rank) F'.Fiber
    let hA := σ.isSmoothAtlas_native IG hσ
    let hA' := σ'.isSmoothAtlas_native IG hσ'
    ∀ (Q : AtlasPseudodifferentialOperator A A' 1)
      (hQ : Q.IsEquivariant IG σ σ' hA hA')
      (Npiece : ℕ) (Lq : Fin Npiece → AtlasPseudodifferentialPiece A A' 1)
      (Rres : L.toAtlasBundlePresentation.SobolevSpace 0 →L[ℂ]
        L'.toAtlasBundlePresentation.SobolevSpace 0),
      (∀ u, Rres (L.toAtlasBundlePresentation.smoothToSobolev 0 u) =
        L'.toAtlasBundlePresentation.smoothToSobolev 0
          ((Q.toLinearMap - ∑ j, (Lq j).toLinearMap) u)) →
      letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
      letI : TopologicalSpace (TotalSpace Unit T) :=
        pullbackTensorTotalTopology πS E D
      letI : TopologicalSpace (TotalSpace Unit T') :=
        pullbackTensorTotalTopology πS E D'
      letI := associatedSphereChartedSpace S
      letI := linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI := isManifold_linearModelChartedSpace
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
      letI (x : B) : FiniteDimensional ℂ (E x) :=
        VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
      let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hA
      let AT' := associatedSphereTensorBundleAtlas (a := a) S E A' σ' hA'
      ∀ (Li : AtlasBundlePresentation AT) (Lo : AtlasBundlePresentation AT')
        (l : ContinuousHermitianMetric T) (_hl : AT.IsSmoothHermitianMetric l)
        (l' : ContinuousHermitianMetric T') (_hl' : AT'.IsSmoothHermitianMetric l')
        (N N' : SmoothFiniteComplexBundle (n := n + r) Z)
        (kGlobal : SmoothHermitianMetric (n := n + r) (r := N.rank) N.Fiber)
        (kGlobal' : SmoothHermitianMetric (n := n + r) (r := N'.rank) N'.Fiber)
        (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η],
        letI := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
        letI := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
        ∀ (e : Iso T N.Fiber)
          (he : IsSmoothAtlasBundleMap AT (nativeSmoothComplexBundleAtlas N.Fiber)
            e.toHom.linearMap)
          (hi : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N.Fiber) AT
            e.symm.toHom.linearMap)
          (e' : Iso T' N'.Fiber)
          (he' : IsSmoothAtlasBundleMap AT' (nativeSmoothComplexBundleAtlas N'.Fiber)
            e'.toHom.linearMap)
          (hi' : IsSmoothAtlasBundleMap (nativeSmoothComplexBundleAtlas N'.Fiber) AT'
            e'.symm.toHom.linearMap),
          (∀ z (v w : T z), kGlobal.pairing z (e.linearEquiv z v) (e.linearEquiv z w) =
            (l.toCore z).inner v w) →
          (∀ z (v w : T' z), kGlobal'.pairing z (e'.linearEquiv z v) (e'.linearEquiv z w) =
            (l'.toCore z).inner v w) →
          let Si := (atlasSmoothSectionEquiv AT (nativeSmoothComplexBundleAtlas N.Fiber)
            e he hi).trans (nativeSmoothSectionLinearEquiv N.Fiber)
          let So := (atlasSmoothSectionEquiv AT' (nativeSmoothComplexBundleAtlas N'.Fiber)
            e' he' hi').trans (nativeSmoothSectionLinearEquiv N'.Fiber)
          let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hA A' σ' hA' Q hQ
          HasNativeVerticalApproximation AT AT' Li Lo N N' kGlobal kGlobal' η Si So V
            (fun p ↦ ∀ ε z ξ (u : E (πS z)) (v : D z),
              (p ε).val z ξ (e.linearEquiv z (u ⊗ₜ[ℂ] v)) =
                e'.linearEquiv z (u ⊗ₜ[ℂ]
                  verticalCutoffFactor S E A σ A' σ' hA hA' J b Npiece Lq ε.val z ξ v))

omit [T2Space B] in
private theorem associatedSphereTensorVertical_native_approximation_of_atlas
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet)
    (atlasProvider : HasAssociatedVerticalAtlasApproximation S E F F' σ σ' hσ hσ' J b hJ)
    (residualProvider : HasAssociatedSphereTensorVerticalResidualPairedSmoothing
      S E F F' σ σ' hσ hσ' L L' J b) :
    HasAssociatedSphereVerticalNativeApproximation S E F F' σ σ' hσ hσ' L L' J b := by
  delta HasAssociatedSphereVerticalNativeApproximation
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  intro A A' hA hA' Q hQ Npiece Lq Rres hRres
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit T') :=
    pullbackTensorTotalTopology πS E D'
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  intro AT AT' Li Lo l hl l' hl' N N' kGlobal kGlobal' η hη
  let := modelTopology (EuclideanSpace ℂ (Fin N.rank)) N.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin N'.rank)) N'.Fiber
  intro e he hi e' he' hi' hpair hpair' Si So V
  have hAtlas : HasAtlasVerticalApproximation Li Lo V
      (fun ε z ξ ↦ TensorProduct.map (LinearMap.id : Module.End ℂ (E (πS z)))
        (verticalCutoffFactor S E A σ A' σ' hA hA' J b Npiece Lq ε z ξ))
      (fun j _u out ↦ ∀ z, πS z ∉ tsupport (J.cutoff j) → out.val z = 0)
      (fun j u out ↦ ∀ x, x ∈ (J.chart j).source →
        x ∈ (S.trivialization (b j)).baseSet → x ∈ (J.frame j).baseSet →
        ∀ y : OrthogonalSphere r,
          let q := (S.trivialization (b j)).toOpenPartialHomeomorph.symm (x, 1)
          out.val (associatedBundleMk G P (OrthogonalSphere r) q y) =
            (J.cutoff j x : ℂ) • associatedSphereTensorFiberEquiv S E σ' q y
              ((tensorSectionOperator (E (projection q)) A.smoothSections
                A'.smoothSections (Q.toLinearMap - ∑ j, (Lq j).toLinearMap)
                (associatedSphereTensorFiberRestriction S E A σ hA q u)).val y)) :=
    atlasProvider Q hQ Npiece Lq Li Lo
  have hResidual := residualProvider Q
    (fun _ ↦ Npiece) (fun _ ↦ Lq) (fun _ ↦ Rres) (fun _ ↦ hRres)
  apply HasNativeVerticalApproximation.of_atlas AT AT' Li Lo V _ _ _ hAtlas l l'
    (fun Wj hs hv ↦ hResidual Wj hs hv Li Lo l hl l' hl') N N' kGlobal kGlobal' η
    e e' he hi he' hi' hpair hpair'
  intro p hsymbol ε z ξ u v
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply] using hsymbol ε z ξ (u ⊗ₜ[ℂ] v)


include k k' in
/-- One native vertical regularization retains its actual tensor symbol and both error bounds. -/
theorem exists_associatedSphereTensorVertical_native_approximation
    (ν : Measure Y) [IsSmoothPositiveMeasure (n := r) ν]
    (L : SmoothBundlePresentation (n := r) (r := F.rank) F.Fiber)
    (L' : SmoothBundlePresentation (n := r) (r := F'.rank) F'.Fiber)
    (J : SmoothBundlePresentation (n := n) (r := a) E)
    (b : Fin J.size → B)
    (hJ : ∀ j, tsupport (J.cutoff j) ⊆ (S.trivialization (b j)).baseSet) :
    HasAssociatedSphereVerticalNativeApproximation S E F F' σ σ' hσ hσ' L L' J b :=
  associatedSphereTensorVertical_native_approximation_of_atlas S E F F' σ σ' hσ hσ'
    L L' J b hJ (exists_associatedSphereTensorVertical_atlas_approximation
      (a := a) S E F F' σ σ' hσ hσ' J b hJ)
      (exists_associatedSphereTensorVerticalResidual_paired_smoothing
        (a := a) S E F F' σ σ' hσ hσ' k k' ν L L' J b hJ)

end AtiyahSinger

end AuxiliaryVerticalApproximation
