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
# The intrinsic index comparison for an associated-sphere cutoff

The comparison uses the full symbol of the actual supplied cutoff family.
-/

@[expose] public noncomputable section

section AuxiliaryCutoffGeneric


namespace AtiyahSinger

open Bundle ComplexBundle Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct

attribute [local instance] continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology

variable {n r d e : ℕ} {ι P B : Type*} [Fintype ι] [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  {F F' : OrthogonalSphere r → Type}
  [∀ y, NormedAddCommGroup (F y)] [∀ y, NormedSpace ℂ (F y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin d)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin d)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin d)) F]
  [IsSmoothComplexBundle (n := r) (r := d) F]
  [∀ y, NormedAddCommGroup (F' y)] [∀ y, NormedSpace ℂ (F' y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin e)) F')]
  [FiberBundle (EuclideanSpace ℂ (Fin e)) F']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin e)) F']
  [IsSmoothComplexBundle (n := r) (r := e) F']
  (σ : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)
  (σ' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
variable [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)

local notation "H" => EuclideanSpace ℝ (Fin (n + r))

variable [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

variable {a a' : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B]
  (E : B → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  (E' : B → Type) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

variable [CompactSpace
  (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]

local notation "Sphere" => OrthogonalSphere r
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := Sphere)

attribute [local instance] continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent tensorTopology sumTopology
  isFiniteRank_tensor isFiniteRank_sum isFiniteRank_pullback isFiniteRank_associatedEquivariant

/-- The supplied reciprocal cutoff PDO has the prescribed index below one threshold. -/
def HasNativeReciprocalCutoffIntrinsicIndex {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M] [IsManifold (𝓡 dimension) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (pfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z)) (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z)) (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (indexValue : ℤ) : Prop :=
  ∃ εBound : ℝ, 0 < εBound ∧ εBound ≤ 1 ∧
    ∀ (Nplus Nminus : SmoothFiniteComplexBundle (n := dimension) M),
      letI := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
      ∀ (sumSource : Iso (fun z : M ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)) Nplus.Fiber)
        (sumTarget : Iso (fun z : M ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)) Nminus.Fiber)
        (η : Measure M) [IsSmoothPositiveMeasure (n := dimension) η]
        (ε : ℝ) (_hεpos : 0 < ε) (_hεsmall : ε ≤ εBound)
        (K : PseudodifferentialOperator (n := dimension) (r := Nplus.rank) (q := Nminus.rank)
          Nplus.Fiber Nminus.Fiber η 1),
        (∃ (pi : ∀ z, CotangentFiber (n := dimension) z → A' z →ₗ[ℂ] A z)
          (qi : ∀ z, CotangentFiber (n := dimension) z → D' z →ₗ[ℂ] D z),
          (∀ z ξ u v, (c₁ z).inner (pfFamily ε z ξ u) v = (c₀ z).inner u (pi z ξ v)) ∧
          (∀ z ξ u v, (d₁ z).inner (qfFamily ε z ξ u) v = (d₀ z).inner u (qi z ξ v)) ∧
          ∃ qK : globalSymbolSpace (n := dimension) (r := Nplus.rank) (q := Nminus.rank)
            Nplus.Fiber Nminus.Fiber 1,
            K.principalSymbol = globalPrincipalSymbolClass Nplus.Fiber Nminus.Fiber 1 qK ∧
            ∀ z ξ (u : A z ⊗[ℂ] D z) (v : A' z ⊗[ℂ] D' z),
              qK.val z ξ (sumSource.linearEquiv z (u, v)) =
                sumTarget.linearEquiv z (reciprocalTensorSymbol
                  (pfFamily ε z ξ) (pi z ξ) (qfFamily ε z ξ) (qi z ξ) (u, v))) →
        K.IsElliptic ∧ indexValue = K.toLinearMap.index

private theorem HasNativeReciprocalCutoffIntrinsicIndex.of_symbolIndex
    {dimension : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimension)) M] [IsManifold (𝓡 dimension) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {A A' D D' : M → Type*}
    [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (A' z)] [∀ z, Module ℂ (A' z)]
    [∀ z, AddCommGroup (D z)] [∀ z, Module ℂ (D z)]
    [∀ z, AddCommGroup (D' z)] [∀ z, Module ℂ (D' z)]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A z ⊗[ℂ] D z) × (A' z ⊗[ℂ] D' z)))]
    [TopologicalSpace (TotalSpace Unit (fun z ↦ (A' z ⊗[ℂ] D z) × (A z ⊗[ℂ] D' z)))]
    (pfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → A z →ₗ[ℂ] A' z)
    (qfFamily : ℝ → ∀ z : M, CotangentFiber (n := dimension) z → D z →ₗ[ℂ] D' z)
    (c₀ : ∀ z, InnerProductSpace.Core ℂ (A z)) (c₁ : ∀ z, InnerProductSpace.Core ℂ (A' z))
    (d₀ : ∀ z, InnerProductSpace.Core ℂ (D z)) (d₁ : ∀ z, InnerProductSpace.Core ℂ (D' z))
    (gZ : SmoothCotangentMetric (n := dimension) (M := M))
    (targetClass : CompactSupportKZero (CotangentTotalSpace (n := dimension) (M := M)))
    (indexValue : ℤ)
    (hFactorTail : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ Rtail : ℝ, 0 < Rtail ∧
        (∀ z ξ (s : ℝ), 0 < s → Rtail ≤ gZ.length z ξ →
          Rtail ≤ gZ.length z (s • ξ) → pfFamily ε z (s • ξ) = (s : ℂ) • pfFamily ε z ξ) ∧
        (∀ z ξ (s : ℝ), 0 < s → Rtail ≤ gZ.length z ξ →
          Rtail ≤ gZ.length z (s • ξ) → qfFamily ε z (s • ξ) = (s : ℂ) • qfFamily ε z ξ) ∧
        ∀ z ξ, Rtail ≤ gZ.length z ξ →
          ∀ (pi : A' z →ₗ[ℂ] A z) (qi : D' z →ₗ[ℂ] D z),
            (∀ u v, (c₁ z).inner (pfFamily ε z ξ u) v = (c₀ z).inner u (pi v)) →
            (∀ u v, (d₁ z).inner (qfFamily ε z ξ u) v = (d₀ z).inner u (qi v)) →
            Function.Bijective (reciprocalTensorSymbol (pfFamily ε z ξ) pi (qfFamily ε z ξ) qi))
    (hSymbolData : HasNativeReciprocalCutoffSymbolIndex
      pfFamily qfFamily c₀ c₁ d₀ d₁ gZ targetClass)
    (hIndex : ∀ (η : Measure M) [IsSmoothPositiveMeasure (n := dimension) η],
      indexValue = analyticIndexOfComponents η targetClass) :
    HasNativeReciprocalCutoffIntrinsicIndex pfFamily qfFamily c₀ c₁ d₀ d₁ indexValue := by
  delta HasNativeReciprocalCutoffSymbolIndex at hSymbolData
  delta HasNativeReciprocalCutoffIntrinsicIndex
  obtain ⟨ε₀, hε₀, hε₀one, hFactorAt⟩ := hFactorTail
  obtain ⟨εPath, hεPath, _hεPathOne, hSymbolAt⟩ := hSymbolData
  refine ⟨min ε₀ εPath, lt_min hε₀ hεPath, (min_le_left ε₀ εPath).trans hε₀one, ?_⟩
  intro Nplus Nminus
  let := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  intro sumSource sumTarget η hη ε hεpos hεsmall K hFactors
  obtain ⟨Rfinal⟩ := nonempty_quantizationPresentation
    (n := dimension) (r := Nplus.rank) (q := Nminus.rank)
    (E := Nplus.Fiber) (F := Nminus.Fiber)
  have hresult := hSymbolAt Nplus Nminus sumSource sumTarget η Rfinal ε hεpos K
    (hFactorAt ε hεpos (hεsmall.trans (min_le_left ε₀ εPath))) hFactors
  exact ⟨hresult.1, (hIndex η).trans (hresult.2 (hεsmall.trans (min_le_right ε₀ εPath)))⟩

private theorem analyticIndexLinearModel_eq_class {Model M : Type*}
    [NormedAddCommGroup Model] [NormedSpace ℝ Model]
    [TopologicalSpace M] [ChartedSpace Model M] [IsManifold 𝓘(ℝ, Model) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {dimension : ℕ} (e : Model ≃L[ℝ] EuclideanSpace ℝ (Fin dimension)) (η : Measure M)
    (hη : letI := linearModelChartedSpace e M
      IsSmoothPositiveMeasure (n := dimension) η)
    (a b : CompactSupportKZero
      (TotalSpace (Model →L[ℝ] ℝ) (fun z : M ↦ TangentSpace 𝓘(ℝ, Model) z →L[ℝ] ℝ)))
    (hab : a = b) :
    letI := linearModelChartedSpace e M
    letI := isManifold_linearModelChartedSpace e M
    letI := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin dimension)) M
    letI := hη
    analyticIndexLinearModel e M a = analyticIndexOfComponents η
      (cotangentKZeroLinearModel e M b) := by
  let := linearModelChartedSpace e M
  let := isManifold_linearModelChartedSpace e M
  let := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin dimension)) M
  let := hη
  have hmodel := analyticIndexLinearModel_eq_comp e M η hη
  exact (DFunLike.congr_fun hmodel a).trans
    (congrArg (fun w ↦ analyticIndexOfComponents η (cotangentKZeroLinearModel e M w)) hab)

open scoped Classical in
/-- The prescribed horizontal and vertical cutoffs determine the native index threshold. -/
def HasAssociatedSphereCutoffIntrinsicIndex
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot) : Prop :=
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
    letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
    letI := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
    letI := S.toIsPrincipalBundle
    letI := associatedSphereChartedSpace S
    letI := associatedSphereIsManifold S
    let A := nativeSmoothComplexBundleAtlas (n := r) (r := d) F
    let A' := nativeSmoothComplexBundleAtlas (n := r) (r := e) F'
    let D := AssociatedEquivariantFiber S.toIsPrincipalBundle σ
    let D' := AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
    letI (z : Z) : AddCommGroup (D z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
    letI (z : Z) : Module ℂ (D z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
    letI (z : Z) : AddCommGroup (D' z) :=
      associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
    letI (z : Z) : Module ℂ (D' z) :=
      associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
    ∀ (hA : σ.IsSmoothAtlas IG A) (hA' : σ'.IsSmoothAtlas IG A')
      (JH : AtlasBundlePresentation A) (Rq : AtlasQuantizationPresentation A A')
      (b : ι → B) (c : ι → OpenPartialHomeomorph B En) (_hc : ∀ i, c i ∈ atlas En B)
      (θ : ι → En → ℝ) (_hθK : ∀ i, HasCompactSupport (θ i))
      (_hθchart : ∀ i, tsupport (θ i) ⊆ (c i).target)
      (_hθbase : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (S.trivialization (b i)).baseSet),
      let split := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
      letI := linearModelChartedSpace split.symm Z
      letI := isManifold_linearModelChartedSpace split.symm Z
      letI := (cotangentLinearModelHomeomorph split.symm Z).symm.t2Space
      letI := (cotangentLinearModelHomeomorph split.symm Z).isOpenEmbedding.locallyCompactSpace
      let πS := associatedBundleProjection («F» := Sphere) S.toIsPrincipalBundle
      let Lq := fun j ↦ (Rq.patch j).toPiece (nativeAtlasGlobalSymbol 1 qfull)
      let pfFamily := PrincipalPseudodifferentialLocalization.horizontalCutoffSymbol S E E' A C JH
      let AD := associatedSphereSmoothBundleAtlas S A σ hA
      let AD' := associatedSphereSmoothBundleAtlas S A' σ' hA'
      let CPv := fun i j ↦ associatedSphereProductChart S (b i) (c i) (Lq j).chart
      let qfFamily (ε : ℝ) (z : Z) (ξ : CotangentFiber (n := n + r) z) : D z →ₗ[ℂ] D' z :=
        ∑ i, ∑ j,
          let y := (associatedSphereTrivialization S (b i) z).2
          let cov := split (covectorInChart (CPv i j) z ξ)
          atlasAssociatedVerticalCutoffFactor AD AD'
            (b i, (Lq j).input.frameIndex) (b i, (Lq j).output.frameIndex) (CPv i j) z
            ((Lq j).symbol ((Lq j).chart y) cov.2)
            (θ i (c i (πS z))) ((Lq j).input.cutoff ((Lq j).chart y))
            ((Lq j).output.cutoff ((Lq j).chart y)) (productFrequencyCutoff ε ‖cov.2‖ ‖cov.1‖)
      let c₀ (z : Z) := h.toCore (πS z)
      let c₁ (z : Z) := h'.toCore (πS z)
      let d₀ (z : Z) :=
        associatedEquivariantMetricCore S.toIsPrincipalBundle σ k.toContinuousHermitianMetric z
      let d₁ (z : Z) :=
        associatedEquivariantMetricCore S.toIsPrincipalBundle σ' k'.toContinuousHermitianMetric z
      ∀ (_gZ : SmoothCotangentMetric (n := n + r) (M := Z)),
        (∀ z : Z, (∑ i, if z ∈ (associatedSphereTrivialization S (b i)).source ∧
            (associatedSphereTrivialization S (b i) z).1 ∈ (c i).source then
          θ i (c i (associatedSphereTrivialization S (b i) z).1) else 0) = 1) →
      letI : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E)) :=
        Pullback.TotalSpace.topologicalSpace Unit E πS
      letI : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E')) :=
        Pullback.TotalSpace.topologicalSpace Unit E' πS
      letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D z)) :=
        pullbackTensorTotalTopology πS E D
      letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)) :=
        pullbackTensorTotalTopology πS E' D'
      letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)) :=
        pullbackTensorTotalTopology πS E' D
      letI : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)) :=
        pullbackTensorTotalTopology πS E D'
      letI : TopologicalSpace (TotalSpace Unit
          (fun z : Z ↦ (E (πS z) ⊗[ℂ] D z) × (E' (πS z) ⊗[ℂ] D' z))) :=
        sumTopology («E» := fun z : Z ↦ E (πS z) ⊗[ℂ] D z)
          («F» := fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)
      letI : TopologicalSpace (TotalSpace Unit
          (fun z : Z ↦ (E' (πS z) ⊗[ℂ] D z) × (E (πS z) ⊗[ℂ] D' z))) :=
        sumTopology («E» := fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)
          («F» := fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)
      HasNativeReciprocalCutoffIntrinsicIndex (A := fun z ↦ E (πS z))
        (A' := fun z ↦ E' (πS z)) (D := D) (D' := D') pfFamily qfFamily c₀ c₁ d₀ d₁
        (associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v))

open scoped Classical in
omit [IsSmoothComplexBundle (n := n) (r := a) E] in
private theorem HasAssociatedSphereCutoffIntrinsicIndex.of_symbolIndex
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot)
    (hu : homogeneousSymbolKClass 1 p hpi = u)
    (hv : equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe = v)
    (factorProvider : HasAssociatedCutoffFactorsHomogeneousTail (ι := ι)
      S σ σ' E E' C h h' qfull k k')
    (symbolProvider : HasAssociatedSphereCutoffSymbolIndex (ι := ι)
      (S := S) (σ := σ) (σ' := σ') (E := E) (E' := E') C h h' k k' p hpi q hqi hqe qfull) :
    HasAssociatedSphereCutoffIntrinsicIndex (ι := ι) S σ σ' E E' C h h' k k' qfull u v := by
  classical
  delta HasAssociatedSphereCutoffIntrinsicIndex
  -- The intrinsic index uses the canonical Borel structure on this same quotient.
  borelize Z
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let := modelTopology (EuclideanSpace ℂ (Fin d)) F
  let := modelTopology (EuclideanSpace ℂ (Fin e)) F'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a)) E
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin a')) E'
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin d)) F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin e)) F'
  let := S.toIsPrincipalBundle
  let := associatedSphereChartedSpace S
  let := associatedSphereIsManifold S
  intro A A' D D'
  let (z : Z) : AddCommGroup (D z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ z
  let (z : Z) : Module ℂ (D z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ z
  let (z : Z) : AddCommGroup (D' z) :=
    associatedEquivariantFiberAddCommGroup S.toIsPrincipalBundle σ' z
  let (z : Z) : Module ℂ (D' z) :=
    associatedEquivariantFiberModule S.toIsPrincipalBundle σ' z
  intro hA hA' JH Rq b c hc θ hθK hθchart hθbase split
  let := linearModelChartedSpace split.symm Z
  let := isManifold_linearModelChartedSpace split.symm Z
  let := (cotangentLinearModelHomeomorph split.symm Z).symm.t2Space
  let := (cotangentLinearModelHomeomorph split.symm Z).isOpenEmbedding.locallyCompactSpace
  intro πS Lq pfFamily AD AD' CPv qfFamily c₀ c₁ d₀ d₁ gZ hpartition
  let : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E)) :=
    Pullback.TotalSpace.topologicalSpace Unit E πS
  let : TopologicalSpace (TotalSpace Unit ((πS : Z → B) *ᵖ E')) :=
    Pullback.TotalSpace.topologicalSpace Unit E' πS
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS E D
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS E' D'
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)) :=
    pullbackTensorTotalTopology πS E' D
  let : TopologicalSpace (TotalSpace Unit (fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)) :=
    pullbackTensorTotalTopology πS E D'
  let : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E (πS z) ⊗[ℂ] D z) × (E' (πS z) ⊗[ℂ] D' z))) :=
    sumTopology («E» := fun z : Z ↦ E (πS z) ⊗[ℂ] D z)
      («F» := fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z)
  let : TopologicalSpace (TotalSpace Unit
      (fun z : Z ↦ (E' (πS z) ⊗[ℂ] D z) × (E (πS z) ⊗[ℂ] D' z))) :=
    sumTopology («E» := fun z : Z ↦ E' (πS z) ⊗[ℂ] D z)
      («F» := fun z : Z ↦ E (πS z) ⊗[ℂ] D' z)
  have hFactorTail := factorProvider hA hA' JH Rq b c hc θ hθK hθchart hθbase gZ hpartition
  have hSymbolData := symbolProvider hA hA' JH Rq b c hc θ hθK hθchart hθbase gZ hpartition
  let targetClass := compactSupportKZeroPullback
    ⟨(cotangentLinearModelHomeomorph split.symm Z).symm,
      (cotangentLinearModelHomeomorph split.symm Z).symm.continuous⟩
    (cotangentLinearModelHomeomorph split.symm Z).symm.isProperMap
    (associatedSphereTwistedProduct S (homogeneousSymbolKClass 1 p hpi)
      (equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe))
  have hIndex (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η] :
      associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
        analyticIndexOfComponents η targetClass := by
    have hclass := congrArg₂ (fun (a : CompactSupportKZero BaseCot)
      (b : EquivariantSupportTripleKZero G SphereCot) ↦ associatedSphereTwistedProduct S a b)
      hu.symm hv.symm
    exact analyticIndexLinearModel_eq_class split.symm η inferInstance _ _ hclass
  exact HasNativeReciprocalCutoffIntrinsicIndex.of_symbolIndex pfFamily qfFamily c₀ c₁ d₀ d₁
    gZ targetClass _ hFactorTail hSymbolData hIndex

open scoped Classical in
/-- One uniform threshold gives ellipticity and the intrinsic index of a supplied cutoff PDO. -/
theorem associated_sphere_cutoff_intrinsic_index_call
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ 1)
    (hCell : C.baseOperator.IsElliptic)
    (ℋ : letI := associatedSphereChartedSpace S
      letI := associatedSphereIsManifold S
      SmoothHorizontalLift (smoothAssociatedSphereProjection S))
    (p : homogeneousGlobalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (hpi : IsEllipticGlobalSymbol E E' p.val)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (h : SmoothHermitianMetric (n := n) (r := a) E)
    (h' : SmoothHermitianMetric (n := n) (r := a') E')
    (pfull : globalSymbolSpace (n := n) (r := a) (q := a') E E' 1)
    (Rp : QuantizationPresentation (n := n) (r := a) (q := a') E E')
    (index : Fin C.size → Fin Rp.size)
    (χ ρ : Fin C.size → En → ℝ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (horigin : ∀ i, C.piece i = ((Rp.patch (index i)).toPiece pfull).coordinateCutoff
      (χ i) (ρ i) (hχ i) (hρ i))
    (hCsum : ∑ i, (C.piece i).globalSymbol = pfull)
    (hptail : ∀ x ξ, 1 ≤ gB.length x ξ → pfull.val x ξ = p.val x ξ)
    (q : homogeneousGlobalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqi : IsEllipticGlobalSymbol F F' q.val)
    (hqe : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σ σ' γ q.val x ξ = q.val x ξ)
    (g : SmoothCotangentMetric (n := r) (M := Sphere))
    (k : SmoothHermitianMetric (n := r) (r := d) F)
    (k' : SmoothHermitianMetric (n := r) (r := e) F')
    (hk : letI := modelTopology (EuclideanSpace ℂ (Fin d)) F
      ∀ (γ : G) (x : Sphere) (s t : F x),
        k.pairing (γ • x) (σ.linearMap γ x s) (σ.linearMap γ x t) = k.pairing x s t)
    (hk' : letI := modelTopology (EuclideanSpace ℂ (Fin e)) F'
      ∀ (γ : G) (x : Sphere) (s t : F' x),
        k'.pairing (γ • x) (σ'.linearMap γ x s) (σ'.linearMap γ x t) = k'.pairing x s t)
    (hlength : ∀ (γ : G) (x : Sphere) (ξ : CotangentFiber (n := r) x),
      g.length (γ • x) (γ • (⟨x, ξ⟩ : SphereCot)).snd = g.length x ξ)
    (qfull : globalSymbolSpace (n := r) (r := d) (q := e) F F' 1)
    (hqfixed : ∀ γ : G, equivariantGlobalSymbolLinearMap IG σ σ' γ qfull.val = qfull.val)
    (hqtail : ∀ x ξ, 1 ≤ g.length x ξ → qfull.val x ξ = q.val x ξ)
    (hqfull : IsEllipticFullGlobalSymbol (r := d) (q := e) F F' 1 qfull.val)
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot)
    (hu : homogeneousSymbolKClass 1 p hpi = u)
    (hv : equivariantHomogeneousSymbolKClass IG σ σ' 1 q hqi hqe = v) :
    HasAssociatedSphereCutoffIntrinsicIndex (ι := ι) S σ σ' E E' C h h' k k' qfull u v := by
  classical
  -- Exact homogeneous tails follow from the original representatives on the unit-radius tail.
  have hpFullTail (x : B) (ξ : CotangentFiber (n := n) x) (s : ℝ) (hs : 0 < s)
      (hξ : 1 ≤ gB.length x ξ) (hsξ : 1 ≤ gB.length x (s • ξ)) :
      pfull.val x (s • ξ) = (s : ℂ) • pfull.val x ξ := by
    have hne : ξ ≠ 0 := by
      intro hz
      rw [(gB.length_eq_zero_iff x ξ).mpr hz] at hξ
      norm_num at hξ
    calc
      pfull.val x (s • ξ) = p.val x (s • ξ) := hptail x (s • ξ) hsξ
      _ = (s : ℂ) • p.val x ξ := by
        simpa only [Real.rpow_one] using p.property.2 x ξ hne s hs
      _ = (s : ℂ) • pfull.val x ξ :=
        congrArg (fun a ↦ (s : ℂ) • a) (hptail x ξ hξ).symm
  have hqFullTail (y : Sphere) (ξ : CotangentFiber (n := r) y) (s : ℝ) (hs : 0 < s)
      (hξ : 1 ≤ g.length y ξ) (hsξ : 1 ≤ g.length y (s • ξ)) :
      qfull.val y (s • ξ) = (s : ℂ) • qfull.val y ξ := by
    have hne : ξ ≠ 0 := by
      intro hz
      rw [(g.length_eq_zero_iff y ξ).mpr hz] at hξ
      norm_num at hξ
    calc
      qfull.val y (s • ξ) = q.val y (s • ξ) := hqtail y (s • ξ) hsξ
      _ = (s : ℂ) • q.val y ξ := by
        simpa only [Real.rpow_one] using q.property.2 y ξ hne s hs
      _ = (s : ℂ) • qfull.val y ξ :=
        congrArg (fun a ↦ (s : ℂ) • a) (hqtail y ξ hξ).symm
  have hFactorTail := associated_actual_cutoff_factors_homogeneous_bijective_call
    (n := n) (r := r) (d := d) (e := e) (ι := ι)
    S σ σ' E E' C hCell Rp pfull index χ ρ hχ hρ horigin
    ℋ gB 1 hpFullTail h h' qfull hqfixed hqfull g 1 hqFullTail k k' hk hk'
  have hSymbolData := associated_sphere_cutoff_symbol_index_call
    (n := n) (r := r) (d := d) (e := e) (ι := ι)
    S σ σ' E E' C hCell ℋ p hpi gB h h' pfull hCsum hptail
    q hqi hqe g k k' hk hk' hlength qfull hqfixed hqtail hqfull
  exact HasAssociatedSphereCutoffIntrinsicIndex.of_symbolIndex S σ σ' E E' C h h' k k'
    p hpi q hqi hqe qfull u v hu hv hFactorTail hSymbolData

end AtiyahSinger

end AuxiliaryCutoffGeneric
