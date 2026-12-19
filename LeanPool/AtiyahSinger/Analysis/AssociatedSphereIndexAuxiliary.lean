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
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexSeed
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenSelection
public import LeanPool.AtiyahSinger.Analysis.NativeGradedFamilySelection
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereVerticalApproximation
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereCutoffComparison

/-!
# Auxiliary interfaces for the associated-sphere index proof

Public module ID: M0119.

This module defines the common representative and Green witness records,
the generic native sum interface, and the conditional index comparisons.
It also constructs atlas and native vertical approximations with their shared
residuals, tensor symbols and two Sobolev error bounds. Geometric threshold
and coordinate comparison lemmas retain the supplied objects and certificates.

Concrete witness selections and the final associated-sphere index equalities
are made in their respective construction and comparison modules.
-/

@[expose] public noncomputable section


section AuxiliaryCutoffSequence

namespace AtiyahSinger

section AssociatedSphereCutoffSequence


open Filter
open scoped Topology

/-- The positive reciprocal cutoff sequence used to choose the shared comparison parameter. -/
def associatedSphereCutoffSequence (m : ℕ) : {ε : ℝ // 0 < ε ∧ ε ≤ 1} :=
  ⟨1 / ((m : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg m)⟩

/-- The fixed reciprocal cutoff parameters tend to zero. -/
theorem associatedSphereCutoffSequence_tendsto :
    Tendsto (fun m ↦ (associatedSphereCutoffSequence m).val) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end AssociatedSphereCutoffSequence

end AtiyahSinger

end AuxiliaryCutoffSequence


section AuxiliaryCutoffBound


namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere lieGroup_orthogonalGroup
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

variable {n r : ℕ} {P B : Type*}
  [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [CompactSpace B] [T2Space B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} {S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection}
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "IG" => 𝓘(ℝ, OrthogonalGroupModel r)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Er" => EuclideanSpace ℝ (Fin r)
local notation "Enr" => EuclideanSpace ℝ (Fin (n + r))
local notation "Y" => OrthogonalSphere r
local notation "Z" => AssociatedBundle G P Y
local notation "πS" => associatedBundleProjection («F» := Y) S.toIsPrincipalBundle

variable
  [MeasurableSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [SecondCountableTopology
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  {u : CompactSupportKZero (CotangentTotalSpace (n := n) (M := B))}
  {v : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
    (CotangentTotalSpace (n := r) (M := OrthogonalSphere r))}
  (s : AssociatedSpherePositiveSeed S μ u v)

local notation "E" => s.baseSource
local notation "E'" => s.baseTarget
local notation "F" => s.fiberSource
local notation "F'" => s.fiberTarget
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "h" => s.baseSourceMetric
local notation "h'" => s.baseTargetMetric
local notation "k" => s.fiberSourceMetric
local notation "k'" => s.fiberTargetMetric
local notation "C" => s.localization
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

/-! The local instances retain the original geometric theorem's canonical models. -/

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereIndexAuxiliaryBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereIndexAuxiliaryBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereIndexAuxiliarySphereSourceTopology :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereIndexAuxiliarySphereTargetTopology :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
local instance : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
local instance : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
local instance : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
local instance : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
local instance (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
local instance (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
local instance (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
local instance (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereIndexAuxiliarySourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D
/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereIndexAuxiliaryTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D
/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereIndexAuxiliarySourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'
/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereIndexAuxiliaryTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'
/-- The topology of the original even tensor sum. -/
local instance associatedSphereIndexAuxiliaryEvenTensorSumTopology :
    TopologicalSpace (TotalSpace Unit (fun z : Z ↦ T z × U' z)) :=
  sumTopology («E» := T) («F» := U')
/-- The topology of the original odd tensor sum. -/
local instance associatedSphereIndexAuxiliaryOddTensorSumTopology :
    TopologicalSpace (TotalSpace Unit (fun z : Z ↦ U z × T' z)) :=
  sumTopology («E» := U) («F» := T')

variable (Rq : AtlasQuantizationPresentation
    (nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber)
    (nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber))

local notation "JH" => s.sphereSourcePresentation.toAtlasBundlePresentation
local notation "JV" => s.baseSourcePresentation
local notation "b" => s.basePartitionCenter
local notation "qa" => nativeAtlasGlobalSymbol 1 s.fiberFullSymbol
local notation "Lq" =>
  fun j ↦ AtlasQuantizationPatch.toPiece (AtlasQuantizationPresentation.patch Rq j) qa
local notation "pfFamily" =>
  s.localization.horizontalCutoffFactor S s.baseSource.Fiber A s.baseTarget.Fiber JH
local notation "qfFamily" =>
  verticalCutoffFactor S s.baseSource.Fiber A σ A' σ' hA hA' JV b Rq.size Lq
local notation "c₀" => fun z : Z ↦ s.baseSourceMetric.toCore (πS z)
local notation "c₁" => fun z : Z ↦ s.baseTargetMetric.toCore (πS z)
local notation "d₀" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ
    s.fiberSourceMetric.toContinuousHermitianMetric z
local notation "d₁" => fun z : Z ↦
  associatedEquivariantMetricCore S.toIsPrincipalBundle σ'
    s.fiberTargetMetric.toContinuousHermitianMetric z
local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}


/-- One geometric threshold works for every supplied native cutoff family with this raw symbol. -/
theorem AssociatedSpherePositiveSeed.exists_cutoff_intrinsic_index_bound :
    letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
    letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
    letI : ChartedSpace Enr Z := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    letI : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (_gZ : SmoothCotangentMetric (n := n + r) (M := Z)),
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (Nplus Nminus : SmoothFiniteComplexBundle (n := n + r) Z),
      letI := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
      ∀ (sumSource : Iso (fun z : Z ↦ T z × U' z) Nplus.Fiber)
        (sumTarget : Iso (fun z : Z ↦ U z × T' z) Nminus.Fiber)
        (η : Measure Z) [IsSmoothPositiveMeasure (n := n + r) η]
        (KFamily : Eps → PseudodifferentialOperator (n := n + r)
          (r := Nplus.rank) (q := Nminus.rank) Nplus.Fiber Nminus.Fiber η 1),
        (∀ ε : Eps,
          ∃ (pi : ∀ z, CotangentFiber (n := n + r) z → (E').Fiber (πS z) →ₗ[ℂ] (E).Fiber (πS z))
            (qi : ∀ z, CotangentFiber (n := n + r) z → D' z →ₗ[ℂ] D z),
            (∀ z ξ u v, (c₁ z).inner (pfFamily ε.val z ξ u) v =
              (c₀ z).inner u (pi z ξ v)) ∧
            (∀ z ξ u v, (d₁ z).inner (qfFamily ε.val z ξ u) v =
              (d₀ z).inner u (qi z ξ v)) ∧
            ∃ qK : globalSymbolSpace (n := n + r)
                (r := Nplus.rank) (q := Nminus.rank) Nplus.Fiber Nminus.Fiber 1,
              (KFamily ε).principalSymbol =
                globalPrincipalSymbolClass Nplus.Fiber Nminus.Fiber 1 qK ∧
              ∀ z ξ (u : T z) (v : U' z),
                qK.val z ξ (sumSource.linearEquiv z (u, v)) =
                  sumTarget.linearEquiv z (reciprocalTensorSymbol
                    (pfFamily ε.val z ξ) (pi z ξ) (qfFamily ε.val z ξ) (qi z ξ) (u, v))) →
        ∀ ε : Eps, ε.val ≤ δ →
          (KFamily ε).IsElliptic ∧
            associatedSphereAnalyticIndex S (associatedSphereTwistedProduct S u v) =
              (KFamily ε).toLinearMap.index := by
  classical
  let : ChartedSpace (En × Er) Z := associatedSphereChartedSpace S
  let : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold S
  let : ChartedSpace Enr Z := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let : IsManifold (𝓡 (n + r)) ∞ Z := isManifold_linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro gZ
  -- Choose the threshold using only the original representatives and the fixed scalar partitions.
  have hBound := associated_sphere_cutoff_intrinsic_index_call
    (n := n) (r := r) (d := (F).rank) (e := (F').rank) (ι := Fin (JV).size)
    S σ σ' (E).Fiber (E').Fiber C s.localization_elliptic (associatedSphereHorizontalLift S)
    s.baseSymbol s.baseSymbol_elliptic s.baseCotangentMetric h h' s.baseFullSymbol
    s.baseQuantization s.patchIndex s.inputCutoff s.outputCutoff
    s.inputCutoff_smooth s.outputCutoff_smooth s.piece_origin
    s.localization_symbol_sum s.baseSymbol_tail s.fiberSymbol s.fiberSymbol_elliptic
    s.fiberSymbol_equivariant s.fiberCotangentMetric k k'
    s.fiberSourceMetric_invariant s.fiberTargetMetric_invariant s.fiberLength_invariant
    s.fiberFullSymbol s.fiberFullSymbol_invariant s.fiberSymbol_tail
    s.fiberFullSymbol_elliptic u v s.baseClass_eq s.fiberClass_eq
    hA hA' JH Rq b (JV).chart (JV).chart_mem_atlas
    (fun j ↦ ((JV).chartCutoff (E).Fiber j).cutoff)
    (fun j ↦ ((JV).chartCutoff (E).Fiber j).compact_support)
    (fun j _ hx ↦ (((JV).chartCutoff (E).Fiber j).support_subset hx).1)
    (fun j _ hx ↦ s.basePartition_subordinate j ((JV).chartCutoff_support_subset (E).Fiber j hx))
    gZ s.basePartition_sum
  obtain ⟨δ, hδ, hδone, hAt⟩ := hBound
  refine ⟨δ, hδ, hδone, ?_⟩
  -- Every subsequent object is supplied by the caller after this same geometric threshold.
  intro Nplus Nminus
  let := modelTopology (EuclideanSpace ℂ (Fin Nplus.rank)) Nplus.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin Nminus.rank)) Nminus.Fiber
  intro sumSource sumTarget η hη KFamily hsymbol ε hε
  exact hAt Nplus Nminus sumSource sumTarget η ε.val ε.property.1 hε
    (KFamily ε) (hsymbol ε)

end AtiyahSinger

end AuxiliaryCutoffBound


section AuxiliaryCoordinateIndexGeneric

namespace AtiyahSinger

open Bundle MeasureTheory
open scoped Manifold ContDiff ComplexConjugate


variable {n r q : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : M → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  {F : M → Type*}
  [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin q)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin q)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin q)) F]

variable [hM : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [hT2 : T2Space M] [hSC : SecondCountableTopology M] [hC : CompactSpace M]
  [MeasurableSpace M] [hBorel : BorelSpace M]
  [hE : IsSmoothComplexBundle (n := n) (r := r) E]
  [hF : IsSmoothComplexBundle (n := n) (r := q) F]
  {μ : Measure M} [hμ : IsSmoothPositiveMeasure (n := n) μ]

include hM hT2 hSC hC hBorel hE hF hμ

namespace PseudodifferentialOperator

/-- The smooth index equals the index of the actual realization in the supplied coordinates. -/
theorem index_eq_sobolevCoordinateRealization
    (P : PseudodifferentialOperator (n := n) (r := r) (q := q) E F μ 1)
    (A : SmoothBundlePresentation (n := n) (r := r) E)
    (B : SmoothBundlePresentation (n := n) (r := q) F)
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (Φ : A.SobolevSpace 1 ≃L[ℂ] X) (Ψ : B.SobolevSpace 0 ≃L[ℂ] Y)
    (hP : P.IsElliptic) :
    P.toLinearMap.index = (P.sobolevCoordinateRealization A B Φ Ψ).index := by
  let T : X →L[ℂ] Y := P.sobolevCoordinateRealization A B Φ Ψ
  -- Transport the scalar target order while retaining the two supplied coordinates.
  let CoordinateIndexAt (t : ℝ) : Prop :=
    ∀ (ψ : B.SobolevSpace t ≃L[ℂ] Y) (R : X →L[ℂ] Y),
      (∀ u, R (Φ (A.smoothToSobolev 1 u)) =
        ψ (B.smoothToSobolev t (P.toLinearMap u))) →
      R.IsFredholm ∧ R.index = P.toLinearMap.index
  have hcoord : CoordinateIndexAt (1 - 1) :=
    P.isFredholm_and_index_eq_of_sobolev_coordinates A B hP 1 Φ
  have hcoordZero : CoordinateIndexAt 0 :=
    Eq.mp (congrArg CoordinateIndexAt (sub_self (1 : ℝ))) hcoord
  -- The coordinate round trip identifies T with the same operator on smooth sections.
  have hT : T.IsFredholm ∧ T.index = P.toLinearMap.index := by
    apply hcoordZero Ψ T
    intro u
    have hroundtrip := Φ.symm_apply_apply (A.smoothToSobolev 1 u)
    have hcancel := congrArg (fun w : A.SobolevSpace 1 ↦
      Ψ (P.sobolevRealization A B 1 0 (by norm_num) w)) hroundtrip
    exact hcancel.trans (congrArg Ψ
      (P.sobolevRealization_smoothToSobolev A B 1 0 (by norm_num) u))
  exact hT.2.symm

end PseudodifferentialOperator

end AtiyahSinger

end AuxiliaryCoordinateIndexGeneric


section AuxiliaryCoefficientIndexGeneric

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent t2Space_cotangent locallyCompactSpace_cotangent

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
local notation "BaseCot" => CotangentTotalSpace (n := n) (M := B)
local notation "SphereCot" => CotangentTotalSpace (n := r) (M := OrthogonalSphere r)

/-- Specialize a coefficient-action certificate to the original represented base
and sphere classes. -/
theorem finrank_ker_sub_finrank_ker_eq_associatedSphere_coefficientIndex
    (u : CompactSupportKZero BaseCot) (v : EquivariantSupportTripleKZero G SphereCot)
    (E E' : SmoothFiniteComplexBundle (n := n) B)
    (p : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := E'.rank)
      E.Fiber E'.Fiber 1)
    (hpi : IsEllipticGlobalSymbol E.Fiber E'.Fiber p.val)
    (hu : homogeneousSymbolKClass 1 p hpi = u)
    (ρ : RepresentationGrothendieckGroup G)
    (hρ : ρ = orthogonalSphereAnalyticIndex r v)
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (L : X →ₗ.[ℂ] Y) (La : Y →ₗ.[ℂ] X)
    (gB : SmoothCotangentMetric (n := n) (M := B))
    (C : PrincipalPseudodifferentialLocalization (a := E.rank) (a' := E'.rank)
      S E.Fiber E'.Fiber μ 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
    let A₀ := nativeSmoothComplexBundleAtlas (n := n) (r := E.rank) E.Fiber
    let A₁ := nativeSmoothComplexBundleAtlas (n := n) (r := E'.rank) E'.Fiber
    let props := nativeAtlasSymbolFunction_homogeneous_properties 1 p.val
      p.property.1 p.property.2 hpi
    C.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
        atlasGlobalPrincipalSymbolClass A₀ A₁ 1
          (atlasRegularizedSymbol A₀ A₁ gB 1 (nativeAtlasSymbolFunction p.val)
            props.1 props.2.1) →
    (∀ (g : SmoothCotangentMetric (n := n) (M := B))
      (pA : AtlasSymbolFunction (n := n) E.Fiber E'.Fiber)
      (hs : IsSmoothOffZeroAtlasSymbol A₀ A₁ pA)
      (hh : IsHomogeneousAtlasSymbol 1 pA) (hi : IsEllipticAtlasSymbol pA),
      C.baseOperator.toAtlasPseudodifferentialOperator.principalSymbol =
          atlasGlobalPrincipalSymbolClass A₀ A₁ 1
            (atlasRegularizedSymbol A₀ A₁ g 1 pA hs hh) →
      analyticIndexOfComponents μ
          (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
            (associatedRepresentationKZero S.toIsPrincipalBundle ρ)
            (atlasSymbolKClass A₀ A₁ pA hs hi)) =
        (Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker) →
    (Module.finrank ℂ L.ker : ℤ) - Module.finrank ℂ La.ker =
      analyticIndexOfComponents μ
        (complexKZeroCompactSupportAction (cotangentProjection (n := n) (M := B))
          (associatedRepresentationKZero S.toIsPrincipalBundle
            (orthogonalSphereAnalyticIndex r v)) u) := by
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E'.rank)) E'.Fiber
  intro A₀ A₁ props hCA hcoefficientAction
  -- The Green formula is applied to this actual homogeneous representative and localization.
  have haction := hcoefficientAction gB (nativeAtlasSymbolFunction p.val)
    props.1 props.2.1 props.2.2 hCA
  -- Native and atlas K classes use the same bundles and symbol; hu identifies the original class.
  have hpClass : atlasSymbolKClass A₀ A₁ (nativeAtlasSymbolFunction p.val)
      props.1 props.2.2 = u :=
    (atlasSymbolKClass_native 1 p.val p.property.1 p.property.2 hpi).trans hu
  -- Normalize both original classes without selecting a new representation or graded operator.
  simpa only [hpClass, hρ] using haction.symm


end AtiyahSinger

end AuxiliaryCoefficientIndexGeneric
