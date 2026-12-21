/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRecordedMaps

/-!
# The selected Green joint graphs

Transport the original closed signed graph comparisons onto the recorded
native metric models, using the identical smooth maps.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section GreenProduction

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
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
local notation "F" => s.fiberSource
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "ν" => s.fiberMeasure
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint s.fiberSourceMetric s.fiberTargetMetric)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D z
local notation "U" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D z
local notation "T'" => fun z : Z ↦ s.baseSource.Fiber (πS z) ⊗[ℂ] D' z
local notation "U'" => fun z : Z ↦ s.baseTarget.Fiber (πS z) ⊗[ℂ] D' z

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

/-! The local instances are the same canonical models used in the original core call. -/
/-- The original smooth positive sphere measure. -/
local instance greenJointGraphSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenJointGraphSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenJointGraphBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenJointGraphBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenJointGraphSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenJointGraphSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenJointGraphBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenJointGraphBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenJointGraphSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenJointGraphSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenJointGraphBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenJointGraphBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenJointGraphSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenJointGraphSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenJointGraphSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenJointGraphTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenJointGraphSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenJointGraphTargetTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D'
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


/-- The recorded forward graded map is the one from the original witness. -/
theorem associatedSphereGreenGraphForwardEq (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawForward s input)
      (associatedSphereGreenPairModelMaps s (associatedSphereGreenPairOfInput s input)).graded := by
  delta associatedSphereGreenPairModelMaps associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix associatedSphereGreenSelectedForward
  rfl

/-- The recorded reverse graded map is the one from the original witness. -/
theorem associatedSphereGreenGraphReverseEq (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawReverse s input)
      (associatedSphereGreenPairModelMaps s
        (associatedSphereGreenPairOfInput s input)).adjoint := by
  delta associatedSphereGreenPairModelMaps associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix associatedSphereGreenSelectedReverse
  rfl

/-- The recorded vertical map at corner ₀ is the original selected map. -/
theorem associatedSphereGreenGraphVerticalEq₀ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawVertical₀ s input =
      (associatedSphereGreenPairOfInput s input).vertical₀ := by
  delta associatedSphereGreenRawVertical₀
    AssociatedSphereGreenPair.vertical₀ associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix
  rfl

/-- The recorded vertical adjoint at corner ₀ is the original selected map. -/
theorem associatedSphereGreenGraphVerticalAdjointEq₀ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawVerticalAdjoint₀ s input =
      (associatedSphereGreenPairOfInput s input).verticalAdjoint₀ := by
  delta associatedSphereGreenRawVerticalAdjoint₀
    AssociatedSphereGreenPair.verticalAdjoint₀ associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix
  rfl

/-- The recorded horizontal adjoint at corner ₀ is the original selected map. -/
theorem associatedSphereGreenGraphHorizontalAdjointEq₀ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawHorizontalAdjoint₀ s input =
      (associatedSphereGreenPairOfInput s input).horizontalAdjoint₀ := by
  delta associatedSphereGreenRawHorizontalAdjoint₀
  rfl

/-- The recorded vertical map at corner ₁ is the original selected map. -/
theorem associatedSphereGreenGraphVerticalEq₁ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawVertical₁ s input =
      (associatedSphereGreenPairOfInput s input).vertical₁ := by
  delta associatedSphereGreenRawVertical₁
    AssociatedSphereGreenPair.vertical₁ associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix
  rfl

/-- The recorded vertical adjoint at corner ₁ is the original selected map. -/
theorem associatedSphereGreenGraphVerticalAdjointEq₁ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawVerticalAdjoint₁ s input =
      (associatedSphereGreenPairOfInput s input).verticalAdjoint₁ := by
  delta associatedSphereGreenRawVerticalAdjoint₁
    AssociatedSphereGreenPair.verticalAdjoint₁ associatedSphereGreenPairOfInput
    associatedSphereGreenPairPrefix
  rfl

/-- The recorded horizontal adjoint at corner ₁ is the original selected map. -/
theorem associatedSphereGreenGraphHorizontalAdjointEq₁ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawHorizontalAdjoint₁ s input =
      (associatedSphereGreenPairOfInput s input).horizontalAdjoint₁ := by
  delta associatedSphereGreenRawHorizontalAdjoint₁
  rfl

/-- The original and recorded graph map records are equal on their identified models. -/
theorem associatedSphereGreenGraphMapsEq (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawModelMaps s input)
      (associatedSphereGreenPairModelMaps s (associatedSphereGreenPairOfInput s input)) :=
  associatedSphereGreenModelMaps_heq s
    (associatedSphereGreenModelEq₀₀ s input) (associatedSphereGreenModelEq₁₁ s input)
    (associatedSphereGreenModelEq₁₀ s input) (associatedSphereGreenModelEq₀₁ s input)
    (associatedSphereGreenRawModelMaps s input)
    (associatedSphereGreenPairModelMaps s (associatedSphereGreenPairOfInput s input))
    (associatedSphereGreenRecordedInclusionEq₀₀ s input)
    (associatedSphereGreenRecordedInclusionEq₁₀ s input)
    (associatedSphereGreenRecordedInclusionEq₀₁ s input)
    (associatedSphereGreenRecordedInclusionEq₁₁ s input)
    (associatedSphereGreenGraphForwardEq s input) (associatedSphereGreenGraphReverseEq s input)

/-- The graph property on the recorded metric models with the original smooth block maps. -/
def AssociatedSphereGreenTransportedGraphData (input : AssociatedSphereGreenCoreInput s) : Prop :=
  sphereContext%[AssociatedSphereGreenModelGraphs s
    (associatedSphereGreenPairModelMaps s (associatedSphereGreenPairOfInput s input))
    H₀ H₁ (associatedSphereGreenRawVertical₀ s input) (associatedSphereGreenRawVertical₁ s input)
    (associatedSphereGreenRawHorizontalAdjoint₀ s input)
    (associatedSphereGreenRawHorizontalAdjoint₁ s input)
    (associatedSphereGreenRawVerticalAdjoint₀ s input)
    (associatedSphereGreenRawVerticalAdjoint₁ s input) (associatedSphereGreenJointTail s input)]

/-- Transport the original graph property onto the same recorded metric models. -/
theorem associatedSphereGreenTransportedGraphs (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenTransportedGraphData s input := by
  have raw : AssociatedSphereGreenRawModelGraphData s input :=
    associatedSphereGreenRawGraphs s input
  delta AssociatedSphereGreenRawModelGraphData at raw
  delta AssociatedSphereGreenTransportedGraphData
  exact associatedSphereGreenModelGraphs_congr s
    (associatedSphereGreenModelEq₀₀ s input) (associatedSphereGreenModelEq₁₁ s input)
    (associatedSphereGreenModelEq₁₀ s input) (associatedSphereGreenModelEq₀₁ s input)
    (associatedSphereGreenGraphMapsEq s input) raw

/-- The graph property with both the recorded metric and smooth maps. -/
def AssociatedSphereGreenSelectedGraphModelData (input : AssociatedSphereGreenCoreInput s) : Prop :=
  sphereContext%[
    let pair := associatedSphereGreenPairOfInput s input
    AssociatedSphereGreenModelGraphs s (associatedSphereGreenPairModelMaps s pair)
      H₀ H₁ pair.vertical₀ pair.vertical₁ pair.horizontalAdjoint₀ pair.horizontalAdjoint₁
      pair.verticalAdjoint₀ pair.verticalAdjoint₁ (associatedSphereGreenJointTail s input)]

/-- Replace the six smooth block maps by their identical recorded maps. -/
theorem associatedSphereGreenSelectedModelGraphs (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenSelectedGraphModelData s input := by
  have transported : AssociatedSphereGreenTransportedGraphData s input :=
    associatedSphereGreenTransportedGraphs s input
  delta AssociatedSphereGreenTransportedGraphData at transported
  delta AssociatedSphereGreenSelectedGraphModelData
  exact associatedSphereGreenModelGraphs_smooth_congr s
    (associatedSphereGreenGraphVerticalEq₀ s input) (associatedSphereGreenGraphVerticalEq₁ s input)
    (associatedSphereGreenGraphHorizontalAdjointEq₀ s input)
    (associatedSphereGreenGraphHorizontalAdjointEq₁ s input)
    (associatedSphereGreenGraphVerticalAdjointEq₀ s input)
    (associatedSphereGreenGraphVerticalAdjointEq₁ s input) transported

/-- The chosen Green operators satisfy the original signed graph comparisons. -/
theorem associatedSphereGreenSelectedGraphs (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenGraphsWith s (associatedSphereGreenPairOfInput s input)
      (associatedSphereGreenJointTail s input) := by
  apply (associatedSphereGreenPairModelGraphs s (associatedSphereGreenPairOfInput s input)
    (associatedSphereGreenJointTail s input)).mp
  exact associatedSphereGreenSelectedModelGraphs s input

end GreenProduction

end AtiyahSinger
