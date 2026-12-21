/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasHomogeneousSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.EquivariantFullSymbolCovariance
public import LeanPool.AtiyahSinger.Analysis.EquivariantPseudodifferentialOperator
public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.GlobalQuantization
public import LeanPool.AtiyahSinger.Analysis.NativePresentationChartCutoff
public import LeanPool.AtiyahSinger.Analysis.OperatorSymbolKClass
public import LeanPool.AtiyahSinger.Analysis.OrthogonalSphereAnalyticIndex
public import LeanPool.AtiyahSinger.Analysis.PrincipalPseudodifferentialLocalization
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereBundle
public import LeanPool.AtiyahSinger.Geometry.SmoothBundlePresentationFrame
public import LeanPool.AtiyahSinger.Topology.AssociatedEquivariantBundle

/-!
# The fixed seed for the associated-sphere index

The chosen original base and sphere operators, metrics, symbol data, and localization packages.
-/

@[expose] public noncomputable section

section AuxiliarySeedTypes


namespace AtiyahSinger

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent
  lieGroup_orthogonalGroup associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology sumTopology isFiniteRank_tensor isFiniteRank_sum
  isFiniteRank_pullback isFiniteRank_associatedEquivariant

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (μ : Measure B) [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Sphere" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Sphere
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := Sphere)

variable (u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B)))
  (v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)))

open scoped Classical in
/-- The original base symbol and its fixed localized native operator. -/
structure AssociatedSphereBaseSeed where
  /-- The specified native source bundle on the base. -/
  baseSource : SmoothFiniteComplexBundle (n := n) B
  /-- The specified native target bundle on the base. -/
  baseTarget : SmoothFiniteComplexBundle (n := n) B
  /-- The original homogeneous base symbol. -/
  baseSymbol : homogeneousGlobalSymbolSpace (n := n)
    (r := baseSource.rank) (q := baseTarget.rank) baseSource.Fiber baseTarget.Fiber 1
  /-- Ellipticity of that homogeneous representative. -/
  baseSymbol_elliptic : IsEllipticGlobalSymbol baseSource.Fiber baseTarget.Fiber baseSymbol.val
  /-- Identification with the original supported base class. -/
  baseClass_eq : homogeneousSymbolKClass 1 baseSymbol baseSymbol_elliptic = u
  /-- The original base cotangent metric. -/
  baseCotangentMetric : SmoothCotangentMetric (n := n) (M := B)
  /-- The original source Hermitian metric. -/
  baseSourceMetric : SmoothHermitianMetric (n := n) (r := baseSource.rank) baseSource.Fiber
  /-- The original target Hermitian metric. -/
  baseTargetMetric : SmoothHermitianMetric (n := n) (r := baseTarget.rank) baseTarget.Fiber
  /-- The full symbol extending the specified homogeneous representative. -/
  baseFullSymbol : globalSymbolSpace (n := n) (r := baseSource.rank) (q := baseTarget.rank)
    baseSource.Fiber baseTarget.Fiber 1
  /-- The original quantization presentation, before localization. -/
  baseQuantization : QuantizationPresentation (n := n)
    (r := baseSource.rank) (q := baseTarget.rank) baseSource.Fiber baseTarget.Fiber
  /-- The actual finite localized operator used in every horizontal corner. -/
  localization : PrincipalPseudodifferentialLocalization
    (a := baseSource.rank) (a' := baseTarget.rank) S baseSource.Fiber baseTarget.Fiber μ 1
  /-- Ellipticity of the specified localized base operator. -/
  localization_elliptic : localization.baseOperator.IsElliptic
  /-- Its pieces sum to this exact full symbol. -/
  localization_symbol_sum : ∑ i, (localization.piece i).globalSymbol = baseFullSymbol
  /-- The full and homogeneous representatives agree on the unit-radius tail. -/
  baseSymbol_tail : ∀ x ξ, 1 ≤ baseCotangentMetric.length x ξ →
    baseFullSymbol.val x ξ = baseSymbol.val x ξ
  /-- The original patch index of each localized piece. -/
  patchIndex : Fin localization.size → Fin baseQuantization.size
  /-- The input spatial cutoff of each actual localized piece. -/
  inputCutoff : Fin localization.size → En → ℝ
  /-- The output spatial cutoff of each actual localized piece. -/
  outputCutoff : Fin localization.size → En → ℝ
  /-- Smoothness of the retained input cutoff. -/
  inputCutoff_smooth : ∀ i, ContDiff ℝ ∞ (inputCutoff i)
  /-- Smoothness of the retained output cutoff. -/
  outputCutoff_smooth : ∀ i, ContDiff ℝ ∞ (outputCutoff i)
  /-- Exact quantization and spatial-cutoff provenance of every piece. -/
  piece_origin : ∀ i, localization.piece i =
    ((baseQuantization.patch (patchIndex i)).toPiece baseFullSymbol).coordinateCutoff
      (inputCutoff i) (outputCutoff i) (inputCutoff_smooth i) (outputCutoff_smooth i)
  /-- The atlas principal-class certificate for the original homogeneous base symbol. -/
  base_atlas_principal :
    letI := modelTopology (EuclideanSpace ℂ (Fin baseSource.rank)) baseSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin baseTarget.rank)) baseTarget.Fiber
    let A₀ := nativeSmoothComplexBundleAtlas (n := n) (r := baseSource.rank) baseSource.Fiber
    let A₁ := nativeSmoothComplexBundleAtlas (n := n) (r := baseTarget.rank) baseTarget.Fiber
    let props := nativeAtlasSymbolFunction_homogeneous_properties 1 baseSymbol.val
      baseSymbol.property.1 baseSymbol.property.2 baseSymbol_elliptic
    localization.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
      atlasGlobalPrincipalSymbolClass A₀ A₁ 1
        (atlasRegularizedSymbol A₀ A₁ baseCotangentMetric 1
          (nativeAtlasSymbolFunction baseSymbol.val) props.1 props.2.1)

open scoped Classical in
/-- The original equivariant fiber symbol, metric, and full-symbol extension. -/
structure AssociatedSphereFiberSymbolSeed where
  /-- The original native fiber source bundle. -/
  fiberSource : SmoothFiniteComplexBundle (n := r) Sphere
  /-- The original native fiber target bundle. -/
  fiberTarget : SmoothFiniteComplexBundle (n := r) Sphere
  /-- The original action on the source fiber bundle. -/
  fiberAction :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    EquivariantStructure G fiberSource.Fiber
  /-- The original action on the target fiber bundle. -/
  fiberTargetAction :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    EquivariantStructure G fiberTarget.Fiber
  /-- Smoothness of the source action in its native manifold model. -/
  fiberAction_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    fiberAction.IsSmooth (n := r) (r := fiberSource.rank) IG
  /-- Smoothness of the target action in its native manifold model. -/
  fiberTargetAction_smooth :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    fiberTargetAction.IsSmooth (n := r) (r := fiberTarget.rank) IG
  /-- The original homogeneous equivariant fiber symbol. -/
  fiberSymbol : homogeneousGlobalSymbolSpace (n := r)
    (r := fiberSource.rank) (q := fiberTarget.rank) fiberSource.Fiber fiberTarget.Fiber 1
  /-- Ellipticity of the homogeneous fiber symbol. -/
  fiberSymbol_elliptic : IsEllipticGlobalSymbol fiberSource.Fiber fiberTarget.Fiber fiberSymbol.val
  /-- Equivariance of the same homogeneous symbol away from zero. -/
  fiberSymbol_equivariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG fiberAction fiberTargetAction γ fiberSymbol.val x ξ =
        fiberSymbol.val x ξ
  /-- Identification with the original equivariant supported class. -/
  fiberClass_eq :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    equivariantHomogeneousSymbolKClass IG fiberAction fiberTargetAction 1 fiberSymbol
      fiberSymbol_elliptic fiberSymbol_equivariant = v
  /-- The original invariant cotangent metric on the fiber sphere. -/
  fiberCotangentMetric : SmoothCotangentMetric (n := r) (M := Sphere)
  /-- The original invariant source Hermitian metric. -/
  fiberSourceMetric : SmoothHermitianMetric (n := r) (r := fiberSource.rank) fiberSource.Fiber
  /-- The original invariant target Hermitian metric. -/
  fiberTargetMetric : SmoothHermitianMetric (n := r) (r := fiberTarget.rank) fiberTarget.Fiber
  /-- Invariance of the source metric for the original action. -/
  fiberSourceMetric_invariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    ∀ (γ : G) (x : Sphere) (s t : fiberSource.Fiber x),
      fiberSourceMetric.pairing (γ • x) (fiberAction.linearMap γ x s)
        (fiberAction.linearMap γ x t) = fiberSourceMetric.pairing x s t
  /-- Invariance of the target metric for the original action. -/
  fiberTargetMetric_invariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    ∀ (γ : G) (x : Sphere) (s t : fiberTarget.Fiber x),
      fiberTargetMetric.pairing (γ • x) (fiberTargetAction.linearMap γ x s)
        (fiberTargetAction.linearMap γ x t) = fiberTargetMetric.pairing x s t
  /-- Invariance of the original cotangent length. -/
  fiberLength_invariant : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
    fiberCotangentMetric.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd =
      fiberCotangentMetric.length x ξ
  /-- The original full invariant fiber symbol. -/
  fiberFullSymbol : globalSymbolSpace (n := r) (r := fiberSource.rank) (q := fiberTarget.rank)
    fiberSource.Fiber fiberTarget.Fiber 1
  /-- Exact invariance of that full symbol. -/
  fiberFullSymbol_invariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    ∀ γ : G, equivariantGlobalSymbolLinearMap IG fiberAction fiberTargetAction γ
      fiberFullSymbol.val = fiberFullSymbol.val
  /-- Agreement with the original homogeneous fiber symbol on the unit-radius tail. -/
  fiberSymbol_tail : ∀ x ξ, 1 ≤ fiberCotangentMetric.length x ξ →
    fiberFullSymbol.val x ξ = fiberSymbol.val x ξ
  /-- Full-symbol ellipticity for the same fiber representative. -/
  fiberFullSymbol_elliptic : IsEllipticFullGlobalSymbol (r := fiberSource.rank)
    (q := fiberTarget.rank) fiberSource.Fiber fiberTarget.Fiber 1 fiberFullSymbol.val

open scoped Classical in
/-- The original fiber quantization and its comparison to the equivariant index. -/
structure AssociatedSphereFiberSeed extends AssociatedSphereFiberSymbolSeed v where
  /-- The original smooth positive measure for the specified fiber operator. -/
  fiberMeasure : Measure Sphere
  /-- Its original smooth positive density certificate. -/
  fiberMeasure_smooth : IsSmoothPositiveMeasure (n := r) fiberMeasure
  /-- The original density is invariant under the specified orthogonal action. -/
  fiberMeasure_invariant : ∀ γ : G, Measure.map (fun y : Sphere ↦ γ • y) fiberMeasure = fiberMeasure
  /-- The actual equivariant fiber PDO used in the Green coefficient formula. -/
  fiberOperator :
    letI := fiberMeasure_smooth
    PseudodifferentialOperator (n := r) (r := fiberSource.rank) (q := fiberTarget.rank)
      fiberSource.Fiber fiberTarget.Fiber fiberMeasure 1
  /-- Equivariance of the specified operator for the specified actions. -/
  fiberOperator_equivariant :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    letI := fiberMeasure_smooth
    fiberOperator.IsEquivariant IG fiberAction fiberTargetAction
      fiberAction_smooth fiberTargetAction_smooth
  /-- Ellipticity of that same operator. -/
  fiberOperator_elliptic :
    letI := fiberMeasure_smooth
    fiberOperator.IsElliptic
  /-- Its principal class is represented by the original full fiber symbol. -/
  fiberOperator_principal :
    letI := fiberMeasure_smooth
    fiberOperator.principalSymbol =
      globalPrincipalSymbolClass fiberSource.Fiber fiberTarget.Fiber 1 fiberFullSymbol
  /-- Its representation index is the index of the original fiber class. -/
  fiberOperator_index :
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberSource.rank)) fiberSource.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber
    letI := fiberMeasure_smooth
    fiberOperator.smoothEquivariantAnalyticIndex IG fiberAction fiberTargetAction
      fiberAction_smooth fiberTargetAction_smooth fiberOperator_equivariant
      fiberOperator_elliptic = orthogonalSphereAnalyticIndex r v
open scoped Classical in
/-- Common original inputs and partitions, fixed before any positive-index analytic stage. -/
structure AssociatedSpherePositiveSeed extends AssociatedSphereBaseSeed S μ u,
    AssociatedSphereFiberSeed v where
  /-- The source sphere presentation shared by Green and horizontal regularization. -/
  sphereSourcePresentation : SmoothBundlePresentation (n := r)
    (r := fiberSource.rank) fiberSource.Fiber
  /-- Target sphere frames over this same finite index set and scalar partition. -/
  sphereTargetFrame : Fin sphereSourcePresentation.size →
    Trivialization (EuclideanSpace ℂ (Fin fiberTarget.rank))
      (π (EuclideanSpace ℂ (Fin fiberTarget.rank)) fiberTarget.Fiber)
  /-- These target frames belong to the original native bundle atlas. -/
  sphereTargetFrame_mem : ∀ j, MemTrivializationAtlas (sphereTargetFrame j)
  /-- The shared sphere cutoffs are supported in those target frames. -/
  sphereTargetFrame_support : ∀ j,
    tsupport (sphereSourcePresentation.cutoff j) ⊆ (sphereTargetFrame j).baseSet
  /-- The common base source presentation, subordinate to the principal atlas. -/
  baseSourcePresentation : SmoothBundlePresentation (n := n)
    (r := baseSource.rank) baseSource.Fiber
  /-- Target base frames over the same base cutoffs. -/
  baseTargetFrame : Fin baseSourcePresentation.size →
    Trivialization (EuclideanSpace ℂ (Fin baseTarget.rank))
      (π (EuclideanSpace ℂ (Fin baseTarget.rank)) baseTarget.Fiber)
  /-- These target base frames belong to the original native bundle atlas. -/
  baseTargetFrame_mem : ∀ j, MemTrivializationAtlas (baseTargetFrame j)
  /-- The shared base cutoffs are supported in those target frames. -/
  baseTargetFrame_support : ∀ j,
    tsupport (baseSourcePresentation.cutoff j) ⊆ (baseTargetFrame j).baseSet
  /-- The principal-chart center chosen for each base cutoff. -/
  basePartitionCenter : Fin baseSourcePresentation.size → B
  /-- Each original base cutoff lies in its specified principal trivialization. -/
  basePartition_subordinate : ∀ j, tsupport (baseSourcePresentation.cutoff j) ⊆
    (S.trivialization (basePartitionCenter j)).baseSet
  /-- The lifted weights from this same base partition sum to one. -/
  basePartition_sum :
    letI := S.toIsPrincipalBundle
    ∀ z : Z, (∑ j, if z ∈ (associatedSphereTrivialization S (basePartitionCenter j)).source ∧
      (associatedSphereTrivialization S (basePartitionCenter j) z).1 ∈
        (baseSourcePresentation.chart j).source then
      (baseSourcePresentation.chartCutoff baseSource.Fiber j).cutoff
        (baseSourcePresentation.chart j
          (associatedSphereTrivialization S (basePartitionCenter j) z).1) else 0) = 1

namespace AssociatedSpherePositiveSeed

variable {S μ u v} (s : AssociatedSpherePositiveSeed S μ u v)

/-- The target sphere presentation retains the source's exact scalar partition. -/
def sphereTargetPresentation : SmoothBundlePresentation (n := r)
    (r := s.fiberTarget.rank) s.fiberTarget.Fiber :=
  s.sphereSourcePresentation.withFrame s.sphereTargetFrame
    s.sphereTargetFrame_mem s.sphereTargetFrame_support

/-- The target base presentation retains the source's exact scalar partition. -/
def baseTargetPresentation : SmoothBundlePresentation (n := n)
    (r := s.baseTarget.rank) s.baseTarget.Fiber :=
  s.baseSourcePresentation.withFrame s.baseTargetFrame
    s.baseTargetFrame_mem s.baseTargetFrame_support

end AssociatedSpherePositiveSeed

end AtiyahSinger

end AuxiliarySeedTypes
