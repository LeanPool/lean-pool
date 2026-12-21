/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorGreenKernelRealization
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexSeed
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalLift
public import LeanPool.AtiyahSinger.Analysis.AtlasMetricL2Equivalence
public import LeanPool.AtiyahSinger.Analysis.EquivariantAtlasOperator
public import LeanPool.AtiyahSinger.Analysis.HermitianMetricPseudodifferentialAdjoint
public import LeanPool.AtiyahSinger.Geometry.AssociatedProductDensity
public import LeanPool.AtiyahSinger.Geometry.AssociatedSphereTensorBundle

/-!
# The four native frames for the associated-sphere Green comparison
-/

@[expose] public noncomputable section

section AuxiliaryGreenTypes

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate
attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  tensorTopology continuousSMul_orthogonalSphere continuousSMul_orthogonalSphereCotangent
  lieGroup_orthogonalGroup
  t2Space_cotangent locallyCompactSpace_cotangent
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
  [MeasurableSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [BorelSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [T2Space
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
  [CompactSpace
    (AssociatedBundle (Matrix.orthogonalGroup (Fin r) ℝ) P (OrthogonalSphere r))]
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
local notation "ν" => s.fiberMeasure
local notation "C" => s.localization
local notation "Q" => s.fiberOperator
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth
local notation "hQ" => s.fiberOperator_equivariant
local notation "hQell" => s.fiberOperator_elliptic
/-! The local instances are the same canonical models used in the original core call. -/
local instance : IsSmoothPositiveMeasure (n := r) ν := s.fiberMeasure_smooth
local instance : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The native model topology on the source bundle over the base. -/
local instance associatedSphereGreenFramesBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The native model topology on the target bundle over the base. -/
local instance associatedSphereGreenFramesBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The native model topology on the source bundle over the sphere. -/
local instance associatedSphereGreenFramesSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The native model topology on the target bundle over the sphere. -/
local instance associatedSphereGreenFramesSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
local instance : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
local instance : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
local instance : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
local instance : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
local instance (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
local instance (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
local instance (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
local instance (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint k k')
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z
/-- The tensor topology on the associated source-source corner. -/
local instance associatedSphereGreenFramesSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor topology on the associated target-source corner. -/
local instance associatedSphereGreenFramesTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor topology on the associated source-target corner. -/
local instance associatedSphereGreenFramesSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor topology on the associated target-target corner. -/
local instance associatedSphereGreenFramesTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D'
local macro "η" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  `(letI : IsFiniteMeasure $measure :=
      isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
    associatedProductMeasure ($principal).toIsPrincipalBundle $measure
      ($seed).fiberMeasure ($seed).fiberMeasure_invariant)
local notation "A₀₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A σ hA
local notation "A₁₀" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A σ hA
local notation "A₀₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseSource.rank) S s.baseSource.Fiber A' σ' hA'
local notation "A₁₁" =>
  associatedSphereTensorBundleAtlas (a := s.baseTarget.rank) S s.baseTarget.Fiber A' σ' hA'
local notation "H₀" => s.localization.horizontalLift S s.baseSource.Fiber A σ s.baseTarget.Fiber hA
local notation "H₁" =>
  s.localization.horizontalLift S s.baseSource.Fiber A' σ' s.baseTarget.Fiber hA'

-- These terms use the atlas and measure supplied by the current seed.
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  `(letI : IsFiniteMeasure $measure :=
       isFiniteMeasure_of_smoothPositiveMeasure (n := $baseDimension) $measure
   letI : ChartedSpace (En × Er) Z := associatedSphereChartedSpace $principal
   letI : IsManifold 𝓘(ℝ, En × Er) ∞ Z := associatedSphereIsManifold $principal
   letI : ChartedSpace Enr Z :=
     linearModelChartedSpace (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n :=
       $baseDimension) (m := $sphereDimension)).symm Z
   letI : IsManifold (𝓡 ($baseDimension + $sphereDimension)) ∞ Z :=
     isManifold_linearModelChartedSpace
       (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := $baseDimension) (m :=
         $sphereDimension)).symm Z
   letI : IsSmoothPositiveMeasure (n := $baseDimension + $sphereDimension) η :=
     isSmoothPositiveMeasure_associatedProductMeasure $principal $measure ν
       ($seed).fiberMeasure_invariant
   $t)

/-- Equivariance of the original atlas operator and its metric adjoint. -/
structure AssociatedSphereFiberAtlasActions where
  /-- Equivariance of the original forward atlas operator. -/
  fiberAtlasOperator_equivariant : sphereContext%[(QA).IsEquivariant IG σ σ' hA hA']
  /-- Equivariance of the literal fiber metric adjoint. -/
  fiberAtlasAdjoint_equivariant : sphereContext%[(JA).IsEquivariant IG σ' σ hA' hA]

/-- The original tensor metric and native bundle coordinates for corner ₀₀. -/
structure AssociatedSphereGreenFrame₀₀ where
  /-- The original tensor metric in corner ₀₀. -/
  atlasMetric₀₀ : sphereContext%[ContinuousHermitianMetric T]
  /-- The original native bundle in corner ₀₀. -/
  native₀₀ : sphereContext%[SmoothFiniteComplexBundle (n := n + r) Z]
  /-- The metric on that same native corner. -/
  nativeMetric₀₀ :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₀₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
      SmoothHermitianMetric (n := n + r) (r := native₀₀.rank) native₀₀.Fiber]
  /-- The selected isomorphism from the original quotient tensor fiber. -/
  nativeIso₀₀ : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₀₀.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
    Iso T native₀₀.Fiber]
  /-- Smoothness of that same forward isomorphism. -/
  nativeIso₀₀_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
      IsSmoothAtlasBundleMap A₀₀
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₀₀.rank) native₀₀.Fiber)
        nativeIso₀₀.toHom.linearMap]
  /-- Smoothness of its actual inverse. -/
  nativeIso₀₀_symm_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank))
        native₀₀.Fiber
      IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₀₀.rank) native₀₀.Fiber)
        A₀₀ nativeIso₀₀.symm.toHom.linearMap]
  /-- Smoothness of the original atlas metric. -/
  atlasMetric₀₀_smooth : sphereContext%[(A₀₀).IsSmoothHermitianMetric atlasMetric₀₀]
  /-- The original tensor-model rank, including rank zero. -/
  native₀₀_rank : sphereContext%[native₀₀.rank = s.baseSource.rank * s.fiberSource.rank]
  /-- The original pure-tensor formula over quotient representatives. -/
  atlasMetric₀₀_pure :
    sphereContext%[∀ (p : P) (y : Y) (u v : s.baseSource.Fiber (projection p)) (a b :
      s.fiberSource.Fiber y),
        (atlasMetric₀₀.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ p y (v ⊗ₜ[ℂ] b)) =
          (h).pairing (projection p) u v * (k).pairing y a b]
  /-- This exact native isomorphism preserves the original tensor metric. -/
  nativeIso₀₀_isometry : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₀₀.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₀₀.rank)) native₀₀.Fiber
    ∀ (z : Z) (v w : T z),
      nativeMetric₀₀.pairing z (nativeIso₀₀.linearEquiv z v) (nativeIso₀₀.linearEquiv z w) =
        (atlasMetric₀₀.toCore z).inner v w]

/-- The original tensor metric and native bundle coordinates for corner ₁₀. -/
structure AssociatedSphereGreenFrame₁₀ where
  /-- The original tensor metric in corner ₁₀. -/
  atlasMetric₁₀ : sphereContext%[ContinuousHermitianMetric U]
  /-- The original native bundle in corner ₁₀. -/
  native₁₀ : sphereContext%[SmoothFiniteComplexBundle (n := n + r) Z]
  /-- The metric on that same native corner. -/
  nativeMetric₁₀ :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₁₀.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
      SmoothHermitianMetric (n := n + r) (r := native₁₀.rank) native₁₀.Fiber]
  /-- The selected isomorphism from the original quotient tensor fiber. -/
  nativeIso₁₀ : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₁₀.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
    Iso U native₁₀.Fiber]
  /-- Smoothness of that same forward isomorphism. -/
  nativeIso₁₀_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
      IsSmoothAtlasBundleMap A₁₀
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₁₀.rank) native₁₀.Fiber)
        nativeIso₁₀.toHom.linearMap]
  /-- Smoothness of its actual inverse. -/
  nativeIso₁₀_symm_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank))
        native₁₀.Fiber
      IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₁₀.rank) native₁₀.Fiber)
        A₁₀ nativeIso₁₀.symm.toHom.linearMap]
  /-- Smoothness of the original atlas metric. -/
  atlasMetric₁₀_smooth : sphereContext%[(A₁₀).IsSmoothHermitianMetric atlasMetric₁₀]
  /-- The original tensor-model rank, including rank zero. -/
  native₁₀_rank : sphereContext%[native₁₀.rank = s.baseTarget.rank * s.fiberSource.rank]
  /-- The original pure-tensor formula over quotient representatives. -/
  atlasMetric₁₀_pure :
    sphereContext%[∀ (p : P) (y : Y) (u v : s.baseTarget.Fiber (projection p)) (a b :
      s.fiberSource.Fiber y),
        (atlasMetric₁₀.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ p y (v ⊗ₜ[ℂ] b)) =
          (h').pairing (projection p) u v * (k).pairing y a b]
  /-- This exact native isomorphism preserves the original tensor metric. -/
  nativeIso₁₀_isometry : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₁₀.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₁₀.rank)) native₁₀.Fiber
    ∀ (z : Z) (v w : U z),
      nativeMetric₁₀.pairing z (nativeIso₁₀.linearEquiv z v) (nativeIso₁₀.linearEquiv z w) =
        (atlasMetric₁₀.toCore z).inner v w]

/-- The original tensor metric and native bundle coordinates for corner ₀₁. -/
structure AssociatedSphereGreenFrame₀₁ where
  /-- The original tensor metric in corner ₀₁. -/
  atlasMetric₀₁ : sphereContext%[ContinuousHermitianMetric T']
  /-- The original native bundle in corner ₀₁. -/
  native₀₁ : sphereContext%[SmoothFiniteComplexBundle (n := n + r) Z]
  /-- The metric on that same native corner. -/
  nativeMetric₀₁ :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₀₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
      SmoothHermitianMetric (n := n + r) (r := native₀₁.rank) native₀₁.Fiber]
  /-- The selected isomorphism from the original quotient tensor fiber. -/
  nativeIso₀₁ : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₀₁.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
    Iso T' native₀₁.Fiber]
  /-- Smoothness of that same forward isomorphism. -/
  nativeIso₀₁_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
      IsSmoothAtlasBundleMap A₀₁
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₀₁.rank) native₀₁.Fiber)
        nativeIso₀₁.toHom.linearMap]
  /-- Smoothness of its actual inverse. -/
  nativeIso₀₁_symm_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank))
        native₀₁.Fiber
      IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₀₁.rank) native₀₁.Fiber)
        A₀₁ nativeIso₀₁.symm.toHom.linearMap]
  /-- Smoothness of the original atlas metric. -/
  atlasMetric₀₁_smooth : sphereContext%[(A₀₁).IsSmoothHermitianMetric atlasMetric₀₁]
  /-- The original tensor-model rank, including rank zero. -/
  native₀₁_rank : sphereContext%[native₀₁.rank = s.baseSource.rank * s.fiberTarget.rank]
  /-- The original pure-tensor formula over quotient representatives. -/
  atlasMetric₀₁_pure :
    sphereContext%[∀ (p : P) (y : Y) (u v : s.baseSource.Fiber (projection p)) (a b :
      s.fiberTarget.Fiber y),
        (atlasMetric₀₁.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ' p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseSource.Fiber σ' p y (v ⊗ₜ[ℂ] b)) =
          (h).pairing (projection p) u v * (k').pairing y a b]
  /-- This exact native isomorphism preserves the original tensor metric. -/
  nativeIso₀₁_isometry : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₀₁.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₀₁.rank)) native₀₁.Fiber
    ∀ (z : Z) (v w : T' z),
      nativeMetric₀₁.pairing z (nativeIso₀₁.linearEquiv z v) (nativeIso₀₁.linearEquiv z w) =
        (atlasMetric₀₁.toCore z).inner v w]

/-- The original tensor metric and native bundle coordinates for corner ₁₁. -/
structure AssociatedSphereGreenFrame₁₁ where
  /-- The original tensor metric in corner ₁₁. -/
  atlasMetric₁₁ : sphereContext%[ContinuousHermitianMetric U']
  /-- The original native bundle in corner ₁₁. -/
  native₁₁ : sphereContext%[SmoothFiniteComplexBundle (n := n + r) Z]
  /-- The metric on that same native corner. -/
  nativeMetric₁₁ :
    sphereContext%[
      letI : TopologicalSpace (TotalSpace Unit native₁₁.Fiber) :=
        modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
      SmoothHermitianMetric (n := n + r) (r := native₁₁.rank) native₁₁.Fiber]
  /-- The selected isomorphism from the original quotient tensor fiber. -/
  nativeIso₁₁ : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₁₁.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
    Iso U' native₁₁.Fiber]
  /-- Smoothness of that same forward isomorphism. -/
  nativeIso₁₁_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
      IsSmoothAtlasBundleMap A₁₁
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₁₁.rank) native₁₁.Fiber)
        nativeIso₁₁.toHom.linearMap]
  /-- Smoothness of its actual inverse. -/
  nativeIso₁₁_symm_smooth :
    sphereContext%[
      letI := modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank))
        native₁₁.Fiber
      IsSmoothAtlasBundleMap
        (nativeSmoothComplexBundleAtlas (n := n + r) (r := native₁₁.rank) native₁₁.Fiber)
        A₁₁ nativeIso₁₁.symm.toHom.linearMap]
  /-- Smoothness of the original atlas metric. -/
  atlasMetric₁₁_smooth : sphereContext%[(A₁₁).IsSmoothHermitianMetric atlasMetric₁₁]
  /-- The original tensor-model rank, including rank zero. -/
  native₁₁_rank : sphereContext%[native₁₁.rank = s.baseTarget.rank * s.fiberTarget.rank]
  /-- The original pure-tensor formula over quotient representatives. -/
  atlasMetric₁₁_pure :
    sphereContext%[∀ (p : P) (y : Y) (u v : s.baseTarget.Fiber (projection p)) (a b :
      s.fiberTarget.Fiber y),
        (atlasMetric₁₁.toCore (associatedBundleMk G P Y p y)).inner
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ' p y (u ⊗ₜ[ℂ] a))
            (associatedSphereTensorFiberEquiv S s.baseTarget.Fiber σ' p y (v ⊗ₜ[ℂ] b)) =
          (h').pairing (projection p) u v * (k').pairing y a b]
  /-- This exact native isomorphism preserves the original tensor metric. -/
  nativeIso₁₁_isometry : sphereContext%[
    letI : TopologicalSpace (TotalSpace Unit native₁₁.Fiber) :=
      modelTopology (EuclideanSpace ℂ (Fin native₁₁.rank)) native₁₁.Fiber
    ∀ (z : Z) (v w : U' z),
      nativeMetric₁₁.pairing z (nativeIso₁₁.linearEquiv z v) (nativeIso₁₁.linearEquiv z w) =
        (atlasMetric₁₁.toCore z).inner v w]

end AtiyahSinger

end AuxiliaryGreenTypes
