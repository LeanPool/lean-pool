/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.TrivialRepresentationRing
public import LeanPool.AtiyahSinger.Analysis.AssociatedCutoffFactorsHomogeneous
public import LeanPool.AtiyahSinger.Analysis.AssociatedExactAdjointLocalization
public import LeanPool.AtiyahSinger.Analysis.AssociatedJointReverseBound
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCommonBasePartition
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexAssembly
public import LeanPool.AtiyahSinger.Analysis.OrthogonalSphereAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereSupportedClass
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalHorizontalRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalDualApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalFamilyRegularization
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGlobalVerticalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalPrincipalSymbol
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorResidualSmoothing
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSobolevExtension
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalSymbolFactor
public import LeanPool.AtiyahSinger.Analysis.AtlasFullSymbolEllipticity
public import LeanPool.AtiyahSinger.Analysis.AtlasGradedCompactApproximationIndex
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePairedLimit
public import LeanPool.AtiyahSinger.Analysis.AtlasNativePrincipalConjugate
public import LeanPool.AtiyahSinger.Analysis.AtlasNativeSumSobolev
public import LeanPool.AtiyahSinger.Analysis.AtlasQuantization
public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.EquivariantSmoothIndexOrder
public import LeanPool.AtiyahSinger.Analysis.FiniteRegularizationNormBounds
public import LeanPool.AtiyahSinger.Analysis.FullModelAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.FullModelIndexProduct
public import LeanPool.AtiyahSinger.Analysis.GradedBlockAlgebra
public import LeanPool.AtiyahSinger.Analysis.GradedBlockLimit
public import LeanPool.AtiyahSinger.Analysis.GradedBlockRealization
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricAdjointIndex
public import LeanPool.AtiyahSinger.Analysis.InvariantFullSymbolRegularization
public import LeanPool.AtiyahSinger.Analysis.LinearModelAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasFullEllipticity
public import LeanPool.AtiyahSinger.Analysis.NativeEllipticRepresentatives
public import LeanPool.AtiyahSinger.Analysis.NativeGradedTensorFamily
public import LeanPool.AtiyahSinger.Analysis.OperatorSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.PrincipalLocalizationQuantization
public import LeanPool.AtiyahSinger.Analysis.ReciprocalHomogeneousPrincipal
public import LeanPool.AtiyahSinger.Analysis.SobolevCoordinateIndex
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereDiscreteCotangent
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereDiscreteProduct
public import LeanPool.AtiyahSinger.Geometry.OrthogonalSmoothAction
public import LeanPool.AtiyahSinger.Geometry.ZeroSphereCotangentProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedGaugeCoefficient
public import LeanPool.AtiyahSinger.Topology.AssociatedGaugeTwistedProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedInvariantMetric
public import LeanPool.AtiyahSinger.Topology.AssociatedSphereTwistedProduct
public import LeanPool.AtiyahSinger.Topology.AssociatedTrivialTwistedProduct
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Index maps, positive representatives, and zero-dimensional sphere-bundle cases

Public module ID: M0120.

P05: the intrinsic associated-sphere analytic index and orthogonal-sphere
equivariant index are defined on their actual cotangent models. Positive
classes admit smooth elliptic representatives, invariant full symbols and
compatible equivariant quantizations. The twisted-product index identity is
proved here when either the base or sphere dimension is zero; the case with
both dimensions positive is proved in the associated-sphere comparison modules.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

open scoped Matrix.Norms.Elementwise

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)

local notation "OG" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle OG P (OrthogonalSphere r)
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)
local notation "C" => fun z : Z ↦ TangentSpace 𝓘(ℝ, En × Er) z →L[ℝ] ℝ

private theorem compactSupportKZeroPullback_productTransport {W X Y T : Type*}
    [TopologicalSpace W]
    [TopologicalSpace X]
    [TopologicalSpace Y]
    [TopologicalSpace T]
    (a : W ≃ₜ X) (e : W ≃ₜ Y) (prod : T ≃ₜ Y) (b : CompactSupportKZero Y) :
    let c := (a.symm.trans e).trans prod.symm
    compactSupportKZeroPullback ⟨a.symm, a.symm.continuous⟩ a.symm.isProperMap
      (compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap b) =
      compactSupportKZeroPullback ⟨c, c.continuous⟩ c.isProperMap
        (compactSupportKZeroPullback ⟨prod, prod.continuous⟩ prod.isProperMap b) := by
  intro c
  have hleft := DFunLike.congr_fun (compactSupportKZeroPullback_comp
    ⟨a.symm, a.symm.continuous⟩ ⟨e, e.continuous⟩
    a.symm.isProperMap e.isProperMap) b
  have hright := DFunLike.congr_fun (compactSupportKZeroPullback_comp
    ⟨c, c.continuous⟩ ⟨prod, prod.continuous⟩ c.isProperMap prod.isProperMap) b
  have heq : (⟨e, e.continuous⟩ : ContinuousMap W Y).comp ⟨a.symm, a.symm.continuous⟩ =
      (⟨prod, prod.continuous⟩ : ContinuousMap T Y).comp ⟨c, c.continuous⟩ := by
    apply ContinuousMap.ext
    intro z
    exact (prod.apply_symm_apply (e (a.symm z))).symm
  have hmid : compactSupportKZeroPullback
      ((⟨e, e.continuous⟩ : ContinuousMap W Y).comp ⟨a.symm, a.symm.continuous⟩)
      (e.isProperMap.comp a.symm.isProperMap) b = compactSupportKZeroPullback
        ((⟨prod, prod.continuous⟩ : ContinuousMap T Y).comp ⟨c, c.continuous⟩)
        (prod.isProperMap.comp c.isProperMap) b := by
    congr 2
  exact hleft.symm.trans (hmid.trans hright)

private theorem associatedSphere_indexOfCoefficients_eq_mul
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (u : CompactSupportKZero BaseCot) (coefficient : ComplexKZero B) (dimension : ℤ)
    (hcoefficient : coefficient = (dimension : ComplexKZero B)) :
    analyticIndexOfComponents μ u * dimension =
      analyticIndexOfComponents μ (complexKZeroCompactSupportAction
        (cotangentProjection (n := n) (M := B)) coefficient u) := by
  have hone : complexKZeroCompactSupportAction
      (cotangentProjection (n := n) (M := B)) (1 : ComplexKZero B) u = u :=
    complexKZeroCompactSupportAction_one (cotangentProjection (n := n) (M := B)) u
  have haction : complexKZeroCompactSupportAction
      (cotangentProjection (n := n) (M := B)) coefficient u = dimension • u := by
    rw [hcoefficient, ← zsmul_one dimension, map_zsmul, AddMonoidHom.zsmul_apply, hone]
  simpa only [zsmul_eq_mul, Int.cast_id, Int.mul_comm] using
    ((congrArg (analyticIndexOfComponents μ) haction).trans
      (map_zsmul (analyticIndexOfComponents μ) dimension u)).symm

private def associatedSphereProductFullDiffeomorph
    (d₀ : letI := associatedSphereChartedSpace S
      letI : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
        prodChartedSpace En B Er (OrthogonalSphere r)
      Z ≃ₘ⟮𝓘(ℝ, En × Er), (𝓡 n).prod (𝓡 r)⟯ (B × OrthogonalSphere r)) :
    letI := associatedSphereChartedSpace S
    letI : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
      prodChartedSpace En B Er (OrthogonalSphere r)
    Z ≃ₘ⟮𝓘(ℝ, En × Er), 𝓘(ℝ, En × Er)⟯ (B × OrthogonalSphere r) := by
  let := associatedSphereChartedSpace S
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  exact {
    d₀.toHomeomorph with
    contMDiff_toFun := by
      let f : Z → B × OrthogonalSphere r := d₀
      have h : ContMDiff 𝓘(ℝ, En × Er) ((𝓡 n).prod (𝓡 r)) ∞ f := d₀.contMDiff
      change ContMDiff 𝓘(ℝ, En × Er) 𝓘(ℝ, En × Er) ∞ f
      rw [← modelWithCornersSelf_prod] at h
      exact h
    contMDiff_invFun := by
      let f : B × OrthogonalSphere r → Z := d₀.symm
      have h : ContMDiff ((𝓡 n).prod (𝓡 r)) 𝓘(ℝ, En × Er) ∞ f := d₀.symm.contMDiff
      change ContMDiff 𝓘(ℝ, En × Er) 𝓘(ℝ, En × Er) ∞ f
      rw [← modelWithCornersSelf_prod] at h
      exact h }

private theorem compactSupportKZeroHomeomorph_productTransport {W X Y T : Type*}
    [TopologicalSpace W]
    [TopologicalSpace X]
    [TopologicalSpace Y]
    [TopologicalSpace T]
    (a : W ≃ₜ X) (e : W ≃ₜ Y) (prod : T ≃ₜ Y)
    (α : CompactSupportKZero X) (b : CompactSupportKZero Y)
    (hα : α = compactSupportKZeroPullback ⟨a.symm, a.symm.continuous⟩ a.symm.isProperMap
      (compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap b)) :
    let c := (a.symm.trans e).trans prod.symm
    compactSupportKZeroHomeomorph c α =
      compactSupportKZeroPullback ⟨prod, prod.continuous⟩ prod.isProperMap b := by
  intro c
  have hclass := hα.trans (compactSupportKZeroPullback_productTransport a e prod b)
  exact (congrArg (compactSupportKZeroHomeomorph c) hclass).trans
    (DFunLike.congr_fun (compactSupportKZeroHomeomorph_symm c.symm) _)

private theorem analyticIndexLinearModel_of_productTransport
    {n m : ℕ} {M N Total : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [T2Space N] [CompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    [TopologicalSpace Total]
    [ChartedSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) Total]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ∞ Total]
    [T2Space Total] [CompactSpace Total] [MeasurableSpace Total] [BorelSpace Total]
    (μ : Measure M) [IsSmoothPositiveMeasure (n := n) μ]
    (ν : Measure N) [IsSmoothPositiveMeasure (n := m) ν] :
    let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
    let I := 𝓘(ℝ, E)
    letI : ChartedSpace E (M × N) :=
      prodChartedSpace (EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin m)) N
    letI : IsManifold I ∞ (M × N) := by
      dsimp only [I, E]
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod (I := 𝓡 n) (I' := 𝓡 m) M N
    ∀ (d : Total ≃ₘ⟮I, I⟯ (M × N))
      (c : TotalSpace (E →L[ℝ] ℝ) (fun x : Total ↦ TangentSpace I x →L[ℝ] ℝ) ≃ₜ
        TotalSpace (E →L[ℝ] ℝ) (fun y : M × N ↦ TangentSpace I y →L[ℝ] ℝ)),
      (∀ z, c z = ⟨d z.proj, z.snd.comp (mfderiv I I d.symm (d z.proj))⟩) →
      let p := cotangentProductModelHomeomorph (n := n) (m := m) M N
      letI := p.symm.t2Space
      letI := p.isOpenEmbedding.locallyCompactSpace
      letI := c.symm.t2Space
      letI := c.isOpenEmbedding.locallyCompactSpace
      ∀ (α : CompactSupportKZero
          (TotalSpace (E →L[ℝ] ℝ) (fun x : Total ↦ TangentSpace I x →L[ℝ] ℝ)))
        (u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := M)))
        (v : CompactSupportKZero (CotangentTotalSpace (n := m) (M := N))),
        compactSupportKZeroHomeomorph c α = compactSupportKZeroPullback
          ⟨p, p.continuous⟩ p.isProperMap (compactSupportKZeroExternalProduct u v) →
        analyticIndexLinearModel
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm Total α =
          analyticIndexOfComponents μ u * analyticIndexOfComponents ν v := by
  let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let I := 𝓘(ℝ, E)
  let : ChartedSpace E (M × N) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin m)) N
  let : IsManifold I ∞ (M × N) := by
    dsimp only [I, E]
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓡 n) (I' := 𝓡 m) M N
  dsimp only
  intro d c hc
  let p := cotangentProductModelHomeomorph (n := n) (m := m) M N
  let := p.symm.t2Space
  let := p.isOpenEmbedding.locallyCompactSpace
  let := c.symm.t2Space
  let := c.isOpenEmbedding.locallyCompactSpace
  intro α u v htransport
  let em := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm
  have hnative := DFunLike.congr_fun (analyticIndexLinearModel_diffeomorph em em d c hc) α
  have hproductIndex := analyticIndexLinearModel_externalProduct μ ν u v
  exact hnative.symm.trans
    ((congrArg (analyticIndexLinearModel em (M × N)) htransport).trans hproductIndex)

/-- The intrinsic analytic index on the associated sphere cotangent bundle. -/
def associatedSphereAnalyticIndex :
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    letI := associatedBundle_t2Space (Y := SphereCot)
      (isPrincipalBundle_pullback (G := OG) (projection := projection)
        (cotangentProjection (n := n) (M := B)))
    letI := associatedBundle_locallyCompactSpace (Y := SphereCot)
      (isPrincipalBundle_pullback (G := OG) (projection := projection)
        (cotangentProjection (n := n) (M := B)))
    let e := associatedSphereCotangentHomeomorph S (associatedSphereHorizontalLift S)
    letI := e.t2Space
    letI := e.symm.isOpenEmbedding.locallyCompactSpace
    CompactSupportKZero (TotalSpace ((En × Er) →L[ℝ] ℝ) C) →+ ℤ := by
  letI := S.toIsPrincipalBundle
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  -- Compactness is proved for the original quotient, not supplied as an extra assumption.
  have hcontrol : associatedControl OG P (OrthogonalSphere r) Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quotient.inductionOn with
    | h v =>
      exact ⟨v, ⟨Set.mem_univ v.1, Set.mem_univ v.2⟩, rfl⟩
  letI : CompactSpace Z := ⟨by
    rw [← hcontrol]
    exact isCompact_associatedControl S.toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  letI := associatedBundle_t2Space (Y := OrthogonalSphere r) S.toIsPrincipalBundle
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  -- The explicit coordinate map preserves the native product norm and bundle topology.
  exact analyticIndexLinearModel
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z

omit [CompactSpace B] [T2Space B] in
private theorem associatedSphere_productIsManifold :
    letI : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
      prodChartedSpace En B Er (OrthogonalSphere r)
    IsManifold 𝓘(ℝ, En × Er) ∞ (B × OrthogonalSphere r) := by
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓡 n) (I' := 𝓡 r) B (OrthogonalSphere r)

private def AssociatedSphereProductDiffeomorphType : Type _ :=
  letI := associatedSphereChartedSpace S
  letI : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  Z ≃ₘ⟮𝓘(ℝ, En × Er), 𝓘(ℝ, En × Er)⟯ (B × OrthogonalSphere r)

private def AssociatedSphereProductCotangentHomeomorphType : Type _ :=
  letI := associatedSphereChartedSpace S
  letI := associatedSphereIsManifold S
  letI : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  letI := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  TotalSpace ((En × Er) →L[ℝ] ℝ) C ≃ₜ
    TotalSpace ((En × Er) →L[ℝ] ℝ)
      (fun x : B × OrthogonalSphere r ↦ TangentSpace 𝓘(ℝ, En × Er) x →L[ℝ] ℝ)

private def HasAssociatedSphereProductDifferential (d : AssociatedSphereProductDiffeomorphType S)
    (c : AssociatedSphereProductCotangentHomeomorphType S) : Prop := by
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  delta AssociatedSphereProductDiffeomorphType at d
  delta AssociatedSphereProductCotangentHomeomorphType at c
  exact ∀ z, c z = ⟨d z.proj,
    z.snd.comp (mfderiv 𝓘(ℝ, En × Er) 𝓘(ℝ, En × Er) d.symm (d z.proj))⟩

private def HasAssociatedSphereProductKClass
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot)
    (c : AssociatedSphereProductCotangentHomeomorphType S) : Prop := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  delta AssociatedSphereProductCotangentHomeomorphType at c
  let prod := cotangentProductModelHomeomorph (n := n) (m := r) B (OrthogonalSphere r)
  let := prod.symm.t2Space
  let := prod.isOpenEmbedding.locallyCompactSpace
  let := c.symm.t2Space
  let := c.isOpenEmbedding.locallyCompactSpace
  exact compactSupportKZeroHomeomorph c (associatedSphereTwistedProduct S u v) =
    compactSupportKZeroPullback ⟨prod, prod.continuous⟩ prod.isProperMap
      (compactSupportKZeroExternalProduct u
        (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)))

private def AssociatedSphereQuotientHomeomorphType : Type _ :=
  letI := S.toIsPrincipalBundle
  AssociatedBundle OG
      (PrincipalBundlePullback (cotangentProjection (n := n) (M := B)) projection) SphereCot ≃ₜ
    BaseCot × SphereCot

private def associatedSphereProductCotangentMap (e : AssociatedSphereQuotientHomeomorphType S) :
    AssociatedSphereProductCotangentHomeomorphType S := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  let a := associatedSphereCotangentHomeomorph S (associatedSphereHorizontalLift S)
  let prod := cotangentProductModelHomeomorph (n := n) (m := r) B (OrthogonalSphere r)
  delta AssociatedSphereQuotientHomeomorphType at e
  exact (a.symm.trans e).trans prod.symm

private def HasAssociatedSphereQuotientKClass
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot)
    (e : AssociatedSphereQuotientHomeomorphType S) : Prop := by
  let := S.toIsPrincipalBundle
  let := associatedBundle_t2Space (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := associatedBundle_locallyCompactSpace (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  delta AssociatedSphereQuotientHomeomorphType at e
  exact associatedSupportTwistedProduct (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)) u v =
    compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap
      (compactSupportKZeroExternalProduct u
        (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)))

private theorem associatedSphere_productKClass_of_quotient
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot)
    (e : AssociatedSphereQuotientHomeomorphType S)
    (hproduct : HasAssociatedSphereQuotientKClass S u v e) :
    HasAssociatedSphereProductKClass S u v (associatedSphereProductCotangentMap S e) := by
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  let a := associatedSphereCotangentHomeomorph S (associatedSphereHorizontalLift S)
  let := associatedBundle_t2Space (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := associatedBundle_locallyCompactSpace (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := a.t2Space
  let := a.symm.isOpenEmbedding.locallyCompactSpace
  let prod := cotangentProductModelHomeomorph (n := n) (m := r) B (OrthogonalSphere r)
  let := prod.symm.t2Space
  let := prod.isOpenEmbedding.locallyCompactSpace
  let w := supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)
  let b := compactSupportKZeroExternalProduct u w
  delta AssociatedSphereQuotientHomeomorphType at e
  dsimp only [HasAssociatedSphereQuotientKClass, id] at hproduct
  have hα : associatedSphereTwistedProduct S u v =
      compactSupportKZeroPullback ⟨a.symm, a.symm.continuous⟩ a.symm.isProperMap
        (compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap b) := by
    exact congrArg (fun k ↦ compactSupportKZeroPullback
      ⟨a.symm, a.symm.continuous⟩ a.symm.isProperMap k) hproduct
  have htransport := compactSupportKZeroHomeomorph_productTransport a e prod
    (associatedSphereTwistedProduct S u v) b hα
  dsimp only [HasAssociatedSphereProductKClass, associatedSphereProductCotangentMap, id]
  exact htransport

private def HasAssociatedSphereProductTransport
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot) : Prop :=
  ∃ (d : AssociatedSphereProductDiffeomorphType S)
    (c : AssociatedSphereProductCotangentHomeomorphType S),
    HasAssociatedSphereProductDifferential S d c ∧ HasAssociatedSphereProductKClass S u v c

private theorem associatedSphere_productIndex_of_transport
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot)
    (htransport : HasAssociatedSphereProductTransport S u v) :
    letI : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
    letI : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
    ∃ (ν : Measure (OrthogonalSphere r)) (hν : IsSmoothPositiveMeasure (n := r) ν),
      letI := hν
      associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
        analyticIndexOfComponents μ u * analyticIndexOfComponents ν
          (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)) := by
  classical
  let : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
  let : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
  let density := exists_smoothPositiveMeasure (n := r) (M := OrthogonalSphere r)
  let ν := density.choose
  let : IsSmoothPositiveMeasure (n := r) ν := density.choose_spec
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  have hcontrol : associatedControl OG P (OrthogonalSphere r) Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    induction z using Quotient.inductionOn with
    | h w => exact ⟨w, ⟨Set.mem_univ w.1, Set.mem_univ w.2⟩, rfl⟩
  let : CompactSpace Z := ⟨by
    rw [← hcontrol]
    exact isCompact_associatedControl S.toIsPrincipalBundle Set.univ isCompact_univ
      (fun _ _ ↦ Iff.rfl)⟩
  let := associatedBundle_t2Space (Y := OrthogonalSphere r) S.toIsPrincipalBundle
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : ChartedSpace (En × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace En B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := n) (r := r) (B := B)
  let a := associatedSphereCotangentHomeomorph S (associatedSphereHorizontalLift S)
  let := associatedBundle_t2Space (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := associatedBundle_locallyCompactSpace (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := a.t2Space
  let := a.symm.isOpenEmbedding.locallyCompactSpace
  let prod := cotangentProductModelHomeomorph (n := n) (m := r) B (OrthogonalSphere r)
  let := prod.symm.t2Space
  let := prod.isOpenEmbedding.locallyCompactSpace
  delta HasAssociatedSphereProductTransport at htransport
  let d := htransport.choose
  let c := htransport.choose_spec.choose
  have hc := htransport.choose_spec.choose_spec.1
  have ht := htransport.choose_spec.choose_spec.2
  dsimp only [HasAssociatedSphereProductDifferential, id] at hc
  dsimp only [HasAssociatedSphereProductKClass, id] at ht
  have hindex := analyticIndexLinearModel_of_productTransport μ ν d c hc
    (associatedSphereTwistedProduct S u v) u
    (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)) ht
  exact ⟨ν, inferInstance, hindex⟩


end AtiyahSinger



section PositiveInputs

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent
  orthogonalGroupChartedSpace lieGroup_orthogonalGroup compactSpace_orthogonalGroup

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "Sphere" => OrthogonalSphere r
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := Sphere)

/-- The actual base symbol, metric, quantization, localization, and source pieces. -/
def HasAssociatedSpherePositiveBaseInputs (u : CompactSupportKZero BaseCot) : Prop :=
  ∃ E E' : SmoothFiniteComplexBundle (n := n) B,
    ∃ p : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := E'.rank)
      E.Fiber E'.Fiber 1,
    ∃ hpi : IsEllipticGlobalSymbol E.Fiber E'.Fiber p.val,
      homogeneousSymbolKClass 1 p hpi = u ∧
    ∃ (gB : SmoothCotangentMetric (n := n) (M := B))
      (_h : SmoothHermitianMetric (n := n) (r := E.rank) E.Fiber)
      (_h' : SmoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber)
      (pfull : globalSymbolSpace (n := n) (r := E.rank) (q := E'.rank) E.Fiber E'.Fiber 1)
      (Rp : QuantizationPresentation (n := n) (r := E.rank) (q := E'.rank) E.Fiber E'.Fiber)
      (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
        S E.Fiber E'.Fiber μ 1),
      (∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ) ∧
      IsEllipticFullGlobalSymbol (r := E.rank) (q := E'.rank) E.Fiber E'.Fiber 1 pfull.val ∧
      (∑ j, (C.piece j).globalSymbol) = pfull ∧
      C.baseOperator.principalSymbol = globalPrincipalSymbolClass E.Fiber E'.Fiber 1 pfull ∧
      C.baseOperator.IsElliptic ∧
      (letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
       letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
       let A₀ := nativeSmoothComplexBundleAtlas (n := n) (r := E.rank) E.Fiber
       let A₁ := nativeSmoothComplexBundleAtlas (n := n) (r := E'.rank) E'.Fiber
       let props := nativeAtlasSymbolFunction_homogeneous_properties 1 p.val
         p.property.1 p.property.2 hpi
       C.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
         atlasGlobalPrincipalSymbolClass A₀ A₁ 1
           (atlasRegularizedSymbol A₀ A₁ gB 1 (nativeAtlasSymbolFunction p.val)
             props.1 props.2.1)) ∧
      ∃ (index : Fin C.size → Fin Rp.size)
        (χ ρ : Fin C.size → EuclideanSpace ℝ (Fin n) → ℝ)
        (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hρ : ∀ j, ContDiff ℝ ∞ (ρ j)),
        (∀ j, C.piece j = ((Rp.patch (index j)).toPiece pfull).coordinateCutoff
          (χ j) (ρ j) (hχ j) (hρ j))

private theorem exists_associatedSphere_positiveBaseInputs (hn : 0 < n)
    (u : CompactSupportKZero BaseCot) : HasAssociatedSpherePositiveBaseInputs S μ u := by
  delta HasAssociatedSpherePositiveBaseInputs
  classical
  -- Positive dimension stabilizes each original class by one common complement.
  obtain ⟨E, E', p, hpi, hu⟩ := exists_smooth_elliptic_representative_of_pos hn u 1
  refine ⟨E, E', p, hpi, hu, ?_⟩
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  let A₀ := nativeSmoothComplexBundleAtlas (n := n) (r := E.rank) E.Fiber
  let A₁ := nativeSmoothComplexBundleAtlas (n := n) (r := E'.rank) E'.Fiber
  obtain ⟨gB⟩ := SmoothCotangentMetric.nonempty (n := n) (M := B)
  obtain ⟨h⟩ := nonempty_smoothHermitianMetric (n := n) (r := E.rank) E.Fiber
  obtain ⟨h'⟩ := nonempty_smoothHermitianMetric (n := n) (r := E'.rank) E'.Fiber
  let props := nativeAtlasSymbolFunction_homogeneous_properties 1 p.val
    p.property.1 p.property.2 hpi
  let pA := atlasRegularizedSymbol A₀ A₁ gB 1 (nativeAtlasSymbolFunction p.val)
    props.1 props.2.1
  let pf : GlobalSymbolFunction (n := n) E.Fiber E'.Fiber := fun x ξ ↦
    (highFrequencyCutoff 1 (EuclideanSpace.single (0 : Fin 1) (gB.length x ξ)) : ℂ) • p.val x ξ
  let pfull : globalSymbolSpace (n := n) (r := E.rank) (q := E'.rank) E.Fiber E'.Fiber 1 :=
    ⟨pf, (isAtlasGlobalSymbol_native_iff 1 pf).mp pA.property⟩
  have hpfull : IsEllipticFullGlobalSymbol (r := E.rank) (q := E'.rank)
      E.Fiber E'.Fiber 1 pfull.val :=
    (isEllipticFullAtlasSymbol_native_iff 1 pf).mp
      ((isEllipticFullAtlasSymbol_atlasRegularizedSymbol_iff A₀ A₁ gB 1
        (nativeAtlasSymbolFunction p.val) props.1 props.2.1).mpr props.2.2)
  have hptail (x : B) (ξ : CotangentFiber (n := n) x) (hξ : 1 ≤ gB.length x ξ) :
      pfull.val x ξ = p.val x ξ := by
    ext s
    exact LinearMap.congr_fun
      ((atlasRegularizedSymbolFunction_cutoff gB (nativeAtlasSymbolFunction p.val)).2 x ξ hξ) s
  obtain ⟨Rp⟩ := nonempty_quantizationPresentation (n := n)
    (r := E.rank) (q := E'.rank) (E := E.Fiber) (F := E'.Fiber)
  -- Refine this very quantization, retaining the full-symbol sum and each original source piece.
  obtain ⟨C, hsum, hprincipal, index, χ, ρ, hχ, hρ, hpieces⟩ :=
    Rp.exists_principalLocalization_of_fullSymbol S E.Fiber E'.Fiber μ pfull
  have hCell : C.baseOperator.IsElliptic := ⟨pfull, hprincipal, hpfull⟩
  have hCA : C.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
      atlasGlobalPrincipalSymbolClass A₀ A₁ 1 pA :=
    C.baseOperator.principalSymbol_toAtlasPseudodifferentialOperator pfull hprincipal
  exact ⟨gB, h, h', pfull, Rp, C, hptail, hpfull, hsum, hprincipal, hCell, hCA,
    index, χ, ρ, hχ, hρ, hpieces⟩

/-- The actual equivariant sphere symbol, invariant metrics, and quantized operator. -/
def HasAssociatedSpherePositiveFiberInputs (v : EquivariantSupportTripleKZero G SphereCot) : Prop :=
  ∃ F F' : SmoothFiniteComplexBundle (n := r) Sphere,
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
    ∃ (σ : EquivariantStructure G F.Fiber) (σ' : EquivariantStructure G F'.Fiber)
      (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
      (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
      (q : homogeneousGlobalSymbolSpace (n := r) (r := F.rank) (q := F'.rank)
        F.Fiber F'.Fiber 1)
      (hqi : IsEllipticGlobalSymbol F.Fiber F'.Fiber q.val)
      (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ),
      equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe = v ∧
    ∃ (g : SmoothCotangentMetric (n := r) (M := Sphere))
      (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
      (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber),
      (∀ (γ : G) (x : Sphere) (s t : F.Fiber x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t) ∧
      (∀ (γ : G) (x : Sphere) (s t : F'.Fiber x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t) ∧
      (∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
        g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ) ∧
    ∃ qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1,
      (∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val) ∧
      (∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ) ∧
      IsEllipticFullGlobalSymbol (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1 qfull.val ∧
    ∃ (Rq : QuantizationPresentation (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber)
      (ν : Measure Sphere) (hν : IsSmoothPositiveMeasure (n := r) ν),
      letI := hν
      ∃ (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
          F.Fiber F'.Fiber ν 1)
        (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (hQell : Q.IsElliptic),
        (∀ γ : G, Measure.map (fun y : Sphere ↦ γ • y) ν = ν) ∧
        Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull ∧
        Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1
          (Rq.regularizedSymbol 1 q.val q.property.1 q.property.2) ∧
        Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
          orthogonalSphereAnalyticIndex r v

private def HasAssociatedSphereFiberOperatorInputs
    (F F' : SmoothFiniteComplexBundle (n := r) Sphere)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1)
    (v : EquivariantSupportTripleKZero G SphereCot) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∃ (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := F.rank) F.Fiber)
    (k' : SmoothHermitianMetric (n := r) (r := F'.rank) F'.Fiber),
    (∀ (γ : G) (x : Sphere) (s t : F.Fiber x),
      k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t) ∧
    (∀ (γ : G) (x : Sphere) (s t : F'.Fiber x),
      k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t) ∧
    (∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ) ∧
  ∃ qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1,
    (∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val) ∧
    (∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ) ∧
    IsEllipticFullGlobalSymbol (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1 qfull.val ∧
  ∃ (Rq : QuantizationPresentation (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber)
    (ν : Measure Sphere) (hν : IsSmoothPositiveMeasure (n := r) ν),
    letI := hν
    ∃ (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
        F.Fiber F'.Fiber ν 1)
      (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (hQell : Q.IsElliptic),
      (∀ γ : G, Measure.map (fun y : Sphere ↦ γ • y) ν = ν) ∧
      Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull ∧
      Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1
        (Rq.regularizedSymbol 1 q.val q.property.1 q.property.2) ∧
      Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
        orthogonalSphereAnalyticIndex r v

private def HasAssociatedSphereFiberQuantizationInputs
    (F F' : SmoothFiniteComplexBundle (n := r) Sphere)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (v : EquivariantSupportTripleKZero G SphereCot) : Prop :=
  letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  ∃ (Rq : QuantizationPresentation (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber)
    (ν : Measure Sphere) (hν : IsSmoothPositiveMeasure (n := r) ν),
    letI := hν
    ∃ (Q : PseudodifferentialOperator (n := r) (r := F.rank) (q := F'.rank)
        F.Fiber F'.Fiber ν 1)
      (hQ : Q.IsEquivariant IG σ σ' hσ hσ') (hQell : Q.IsElliptic),
      (∀ γ : G, Measure.map (fun y : Sphere ↦ γ • y) ν = ν) ∧
      Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull ∧
      Q.principalSymbol = globalPrincipalSymbolClass F.Fiber F'.Fiber 1
        (Rq.regularizedSymbol 1 q.val q.property.1 q.property.2) ∧
      Q.smoothEquivariantAnalyticIndex IG σ σ' hσ hσ' hQ hQell =
        orthogonalSphereAnalyticIndex r v

private theorem exists_associatedSphere_fiberQuantizationInputs
    (F F' : SmoothFiniteComplexBundle (n := r) Sphere)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1)
    (hqi : IsEllipticGlobalSymbol F.Fiber F'.Fiber q.val)
    (hqe : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (v : EquivariantSupportTripleKZero G SphereCot)
    (hv : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe = v)
    (qfull : globalSymbolSpace (n := r) (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1)
    (hqfixed : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqfull : IsEllipticFullGlobalSymbol (r := F.rank) (q := F'.rank) F.Fiber F'.Fiber 1 qfull.val)
    (hqclass : ∀ R : QuantizationPresentation (n := r) (r := F.rank) (q := F'.rank)
        F.Fiber F'.Fiber,
      globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull =
        globalPrincipalSymbolClass F.Fiber F'.Fiber 1
          (R.regularizedSymbol 1 q.val q.property.1 q.property.2)) :
    HasAssociatedSphereFiberQuantizationInputs F F' σ σ' hσ hσ' q qfull v := by
  delta HasAssociatedSphereFiberQuantizationInputs
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  let Rq := Classical.choice (nonempty_quantizationPresentation (n := r)
    (r := F.rank) (q := F'.rank) (E := F.Fiber) (F := F'.Fiber))
  have hmeasure := exists_invariant_smoothPositiveMeasure G IG (n := r) (M := Sphere)
  let ν := hmeasure.choose
  have hν := hmeasure.choose_spec.1
  have hνinv := hmeasure.choose_spec.2
  let := hν
  have hfixed (γ : G) : equivariantPrincipalSymbolRepresentation IG σ σ' hσ hσ' 1 γ
      (globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull) =
        globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull := by
    rw [equivariantPrincipalSymbolRepresentation_class]
    congr 1
    apply Subtype.ext
    exact hqfixed γ
  have hoperator := PseudodifferentialOperator.exists_equivariant_principalSymbol
    (μ := ν) IG σ σ' hσ hσ' 1 (globalPrincipalSymbolClass F.Fiber F'.Fiber 1 qfull) hfixed
  let Q := hoperator.choose
  have hQ := hoperator.choose_spec.1
  have hQpr := hoperator.choose_spec.2
  have hQell : Q.IsElliptic := ⟨qfull, hQpr, hqfull⟩
  have hQreg := hQpr.trans (hqclass Rq)
  refine ⟨Rq, ν, hν, Q, hQ, hQell, hνinv, hQpr, hQreg, ?_⟩
  -- The full original orthogonal representation index is computed by this same Q.
  have hindex := equivariantAnalyticIndexMap_eq_smooth_of_homogeneous
    σ σ' hσ hσ' ν Q hQ Rq q hQreg hqi hqe
  have hmap : orthogonalSphereAnalyticIndex r = equivariantAnalyticIndexMap
      (VG := OrthogonalGroupModel r) («G» := G) (n := r) (M := Sphere) := by
    simp only [orthogonalSphereAnalyticIndex, id_eq]
    congr 1
    · exact (BorelSpace.measurable_eq (α := Sphere)).symm
    · exact proof_irrel_heq _ _
  rw [hmap, ← hv]
  exact hindex.symm

private theorem exists_associatedSphere_fiberOperatorInputs
    (F F' : SmoothFiniteComplexBundle (n := r) Sphere)
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure G F.Fiber)
    (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      EquivariantStructure G F'.Fiber)
    (hσ : σ.IsSmooth (n := r) (r := F.rank) IG)
    (hσ' : σ'.IsSmooth (n := r) (r := F'.rank) IG)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := F.rank) (q := F'.rank)
      F.Fiber F'.Fiber 1)
    (hqi : IsEllipticGlobalSymbol F.Fiber F'.Fiber q.val)
    (hqe : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (v : EquivariantSupportTripleKZero G SphereCot)
    (hv : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
      equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe = v) :
    HasAssociatedSphereFiberOperatorInputs F F' σ σ' hσ hσ' q v := by
  delta HasAssociatedSphereFiberOperatorInputs
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F'.rank)) F'.Fiber
  have hmetric := exists_invariant_smoothCotangentMetric («G» := G) (n := r) (M := Sphere) IG
  let g := hmetric.choose
  have hg := hmetric.choose_spec
  have hsource := exists_invariant_smoothHermitianMetric IG σ hσ
  let k := hsource.choose
  have hk := hsource.choose_spec
  have htarget := exists_invariant_smoothHermitianMetric IG σ' hσ'
  let k' := htarget.choose
  have hk' := htarget.choose_spec
  have hlength (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x) :
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ :=
    congrArg Real.sqrt (hg γ x ξ ξ)
  refine ⟨g, k, k', hk, hk', hlength, ?_⟩
  -- The invariant radial field keeps this same homogeneous tail, including its actual action.
  have hregularization := exists_invariant_fullSymbol_regularization IG σ σ' 1 q hqi hqe g hlength
  let qfull := hregularization.choose
  have hqfixed := hregularization.choose_spec.2.1
  have hqtail := hregularization.choose_spec.2.2.1
  have hqfull := hregularization.choose_spec.2.2.2.1
  have hqclass := hregularization.choose_spec.2.2.2.2
  refine ⟨qfull, hqfixed, hqtail, hqfull, ?_⟩
  exact exists_associatedSphere_fiberQuantizationInputs F F' σ σ' hσ hσ' q hqi hqe v hv
    qfull hqfixed hqfull hqclass

private theorem exists_associatedSphere_positiveFiberInputs (hr : 0 < r)
    (v : EquivariantSupportTripleKZero G SphereCot) : HasAssociatedSpherePositiveFiberInputs v := by
  delta HasAssociatedSpherePositiveFiberInputs
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨F, F', σ, σ', hσ, hσ', q, hqi, hqe, hv⟩ :=
    exists_equivariant_smooth_elliptic_representative_of_pos
      (VG := OrthogonalGroupModel r) («G» := G) (M := Sphere) hr 1 v
  exact ⟨F, F', σ, σ', hσ, hσ', q, hqi, hqe, hv,
    exists_associatedSphere_fiberOperatorInputs F F' σ σ' hσ hσ' q hqi hqe v hv⟩

/-- Select actual full-symbol and equivariant operator inputs for the original positive classes. -/
theorem exists_associatedSphere_positiveIndexInputs (hn : 0 < n) (hr : 0 < r)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot) :
    HasAssociatedSpherePositiveBaseInputs S μ u ∧ HasAssociatedSpherePositiveFiberInputs v :=
  ⟨exists_associatedSphere_positiveBaseInputs S μ hn u,
    exists_associatedSphere_positiveFiberInputs hr v⟩

end AtiyahSinger

end PositiveInputs

section ZeroSphere

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

variable {n : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin 0) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 0) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas 0 (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]

local notation "OG" => Matrix.orthogonalGroup (Fin 0) ℝ
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "E0" => EuclideanSpace ℝ (Fin 0)
local notation "Z" => AssociatedBundle OG P (OrthogonalSphere 0)
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := 0) (M := OrthogonalSphere 0)

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
private theorem associatedSphere_zero_productTransport
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot) :
    HasAssociatedSphereProductTransport S u v := by
  classical
  delta HasAssociatedSphereProductTransport
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  have hact (g : OG) (y : OrthogonalSphere 0) : g • y = y := by
    rw [Subsingleton.elim g 1, one_smul]
  have hgeometry := exists_associatedSphere_productDiffeomorph_of_trivial_action S hact
  let d₀ := hgeometry.choose
  have hd₀ := hgeometry.choose_spec
  let := orthogonalGroupChartedSpace 0
  let := lieGroup_orthogonalGroup 0
  let := compactSpace_orthogonalGroup 0
  let : MeasurableSpace OG := borel OG
  let : BorelSpace OG := ⟨rfl⟩
  let : ChartedSpace (En × E0) (B × OrthogonalSphere 0) :=
    prodChartedSpace En B E0 (OrthogonalSphere 0)
  let := associatedSphere_productIsManifold (n := n) (r := 0) (B := B)
  let H := associatedSphereHorizontalLift S
  let := associatedBundle_t2Space (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  let := associatedBundle_locallyCompactSpace (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := n) (M := B)))
  -- The two supplied quotient product maps retain the principal and fiber coordinates.
  let d := associatedSphereProductFullDiffeomorph S d₀
  have hproductData :=
    exists_associatedSupportTwistedProduct_eq_externalProduct_of_subsingleton
      (G := OG) (projection := projection) (Y := SphereCot)
      (cotangentProjection (n := n) (M := B))
  let e := hproductData.choose
  have he := hproductData.choose_spec.1
  have hproduct := hproductData.choose_spec.2
  have hproductUV := hproduct u v
  let c := associatedSphereProductCotangentMap S e
  have hc : HasAssociatedSphereProductDifferential S d c := by
    dsimp only [HasAssociatedSphereProductDifferential, associatedSphereProductCotangentMap, id]
    intro z
    exact associatedSphereCotangentProduct_inverseDifferential_of_zero S H d hd₀ e he z
  have htransport := associatedSphere_productKClass_of_quotient S u v e hproductUV
  exact ⟨d, c, hc, htransport⟩

/-- The original P05 identity for the zero-dimensional sphere. -/
theorem associatedSphere_zero_index_call
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot) :
    associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
      analyticIndexOfComponents μ
        (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
          (associatedRepresentationKZero S.toIsPrincipalBundle
            (orthogonalSphereAnalyticIndex 0 v)) u) := by
  classical
  let := orthogonalGroupChartedSpace 0
  let := lieGroup_orthogonalGroup 0
  let := compactSpace_orthogonalGroup 0
  let : MeasurableSpace OG := borel OG
  let : BorelSpace OG := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere 0) := borel (OrthogonalSphere 0)
  let : BorelSpace (OrthogonalSphere 0) := ⟨rfl⟩
  have htransport := associatedSphere_zero_productTransport S u v
  have hproduct := associatedSphere_productIndex_of_transport S μ u v htransport
  let ν := hproduct.choose
  have hν := hproduct.choose_spec.choose
  have hindex := hproduct.choose_spec.choose_spec
  let := hν
  let w := supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)
  -- Only O(0) is reduced to dimension; its original coefficient map remains unchanged.
  have hmap : orthogonalSphereAnalyticIndex 0 = equivariantAnalyticIndexMap
      (VG := OrthogonalGroupModel 0) (G := OG) (n := 0) (M := OrthogonalSphere 0) := by
    simp only [orthogonalSphereAnalyticIndex, id_eq]
    congr 1
  have hdim : representationDimension OG (orthogonalSphereAnalyticIndex 0 v) =
      analyticIndexOfComponents ν w := by
    rw [hmap]
    exact DFunLike.congr_fun (representationDimension_equivariantAnalyticIndexMap
      (n := 0) (M := OrthogonalSphere 0) (VG := OrthogonalGroupModel 0) (G := OG) ν) v
  have hcoeff : associatedRepresentationKZero S.toIsPrincipalBundle
      (orthogonalSphereAnalyticIndex 0 v) = (analyticIndexOfComponents ν w : ComplexKZero B) := by
    rw [representation_eq_intCast_dimension_of_subsingleton (orthogonalSphereAnalyticIndex 0 v),
      map_intCast, hdim]
  exact hindex.trans (associatedSphere_indexOfCoefficients_eq_mul μ u _ _ hcoeff)

end AtiyahSinger

end ZeroSphere

section ZeroBase

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

variable {r : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) B] [IsManifold (𝓡 0) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 0) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := 0) μ]

local notation "OG" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "E0" => EuclideanSpace ℝ (Fin 0)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle OG P (OrthogonalSphere r)
local notation "BaseCot" => CotangentTotalSpace (n := 0) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)

omit [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] in
private theorem associatedSphere_zero_base_productTransport
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot) :
    ∃ θ : C(P, OG),
      (∀ (p : P) (g : OG), θ (MulOpposite.op g • p) = θ p * g) ∧
        HasAssociatedSphereProductTransport S u v := by
  classical
  delta HasAssociatedSphereProductTransport
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  let : DiscreteTopology B := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) B
  have hgeometry := exists_associatedSphere_productDiffeomorph_of_discreteTopology S
  let θ := hgeometry.choose
  have hθ := hgeometry.choose_spec.1
  let d₀ := hgeometry.choose_spec.2.choose
  have hd₀ := hgeometry.choose_spec.2.choose_spec
  let := orthogonalGroupChartedSpace r
  let := lieGroup_orthogonalGroup r
  let := compactSpace_orthogonalGroup r
  let : MeasurableSpace OG := borel OG
  let : BorelSpace OG := ⟨rfl⟩
  let : ChartedSpace (E0 × Er) (B × OrthogonalSphere r) :=
    prodChartedSpace E0 B Er (OrthogonalSphere r)
  let := associatedSphere_productIsManifold (n := 0) (r := r) (B := B)
  let H := associatedSphereHorizontalLift S
  let := associatedBundle_t2Space (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := 0) (M := B)))
  let := associatedBundle_locallyCompactSpace (Y := SphereCot)
    (isPrincipalBundle_pullback (G := OG) (projection := projection)
      (cotangentProjection (n := 0) (M := B)))
  -- The two supplied quotient product maps retain the principal and fiber coordinates.
  let d := associatedSphereProductFullDiffeomorph S d₀
  have hproductData :=
    exists_associatedSupportTwistedProduct_eq_externalProduct_of_gauge
      (G := OG) (projection := projection) (Y := SphereCot)
      (cotangentProjection (n := 0) (M := B)) θ hθ
  let e := hproductData.choose
  have he := hproductData.choose_spec.1
  have hproduct := hproductData.choose_spec.2
  have hproductUV := hproduct u v
  let c := associatedSphereProductCotangentMap S e
  have hc : HasAssociatedSphereProductDifferential S d c := by
    dsimp only [HasAssociatedSphereProductDifferential, associatedSphereProductCotangentMap, id]
    intro z
    exact associatedSphereCotangentProduct_inverseDifferential_of_base_dim_zero S H θ d hd₀ e he z
  have htransport := associatedSphere_productKClass_of_quotient S u v e hproductUV
  exact ⟨θ, hθ, d, c, hc, htransport⟩

/-- The original P05 identity for a zero-dimensional base. -/
theorem associatedSphere_zero_base_index_call
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero OG SphereCot) :
    associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
      analyticIndexOfComponents μ
        (complexKZeroCompactSupportAction (cotangentProjection (n := 0) (M := B))
          (associatedRepresentationKZero S.toIsPrincipalBundle
            (orthogonalSphereAnalyticIndex r v)) u) := by
  classical
  let := orthogonalGroupChartedSpace r
  let := lieGroup_orthogonalGroup r
  let := compactSpace_orthogonalGroup r
  let : MeasurableSpace OG := borel OG
  let : BorelSpace OG := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
  let : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
  have htransport := associatedSphere_zero_base_productTransport S u v
  let θ := htransport.choose
  have hθ := htransport.choose_spec.1
  have hproduct := associatedSphere_productIndex_of_transport S μ u v htransport.choose_spec.2
  let ν := hproduct.choose
  have hν := hproduct.choose_spec.choose
  have hindex := hproduct.choose_spec.choose_spec
  let := hν
  let w := supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget v)
  -- The original gauge trivializes the actual coefficient bundle before taking its dimension.
  have hmap : orthogonalSphereAnalyticIndex r = equivariantAnalyticIndexMap
      (VG := OrthogonalGroupModel r) (G := OG) (n := r) (M := OrthogonalSphere r) := by
    simp only [orthogonalSphereAnalyticIndex, id_eq]
    congr 1
  have hdim : representationDimension OG (orthogonalSphereAnalyticIndex r v) =
      analyticIndexOfComponents ν w := by
    rw [hmap]
    exact DFunLike.congr_fun (representationDimension_equivariantAnalyticIndexMap
      (n := r) (M := OrthogonalSphere r) (VG := OrthogonalGroupModel r) (G := OG) ν) v
  have hcoeff : associatedRepresentationKZero S.toIsPrincipalBundle
      (orthogonalSphereAnalyticIndex r v) = (analyticIndexOfComponents ν w : ComplexKZero B) := by
    exact (associatedRepresentationKZero_eq_dimension_of_gauge S.toIsPrincipalBundle θ hθ
      (orthogonalSphereAnalyticIndex r v)).trans
        (congrArg (fun k : ℤ ↦ (k : ComplexKZero B)) hdim)
  exact hindex.trans (associatedSphere_indexOfCoefficients_eq_mul μ u _ _ hcoeff)

end AtiyahSinger

end ZeroBase
