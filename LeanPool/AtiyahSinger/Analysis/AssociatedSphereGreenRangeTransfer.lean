/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenPairWitness
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenCertificateAssembly

/-!
# Range and index data on abstract native Green models

Keep the four native metric bundles abstract while forming the two operator
carriers and the signed kernel dimensions. This permits comparison of the
originally selected models with their recorded counterparts.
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
local instance greenRangeModelSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenRangeModelSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenRangeModelBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenRangeModelBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenRangeModelSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenRangeModelSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenRangeModelBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenRangeModelBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenRangeModelSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenRangeModelSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenRangeModelBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenRangeModelBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenRangeModelSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenRangeModelSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenRangeModelSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenRangeModelTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenRangeModelSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenRangeModelTargetTargetCornerTopology :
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


/-- The Green range and coefficient-index data on the four prescribed native models. -/
def AssociatedSphereGreenRangeOnModels
    (source₀ source₁ target₀ target₁ : AssociatedSphereNativeMetricBundle s)
    (graded : associatedSphereGreenGradedOperatorType s source₀ source₁ target₀ target₁)
    (adjoint : associatedSphereGreenGradedOperatorType s target₀ target₁ source₀ source₁) :
    Prop := by
  delta associatedSphereGreenGradedOperatorType at graded adjoint
  exact sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin source₀.1.rank)) source₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin source₁.1.rank)) source₁.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₀.1.rank)) target₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₁.1.rank)) target₁.1.Fiber
    HasNativeGradedGreenRangeData graded adjoint
      (AssociatedSphereGreenIndexFormula s
        ((Module.finrank ℂ graded.ker : ℤ) - Module.finrank ℂ adjoint.ker))]

/-- The range and index data on the native models originally selected by the
common certificate. -/
def AssociatedSphereGreenRawRangeData (input : AssociatedSphereGreenCoreInput s) : Prop :=
  AssociatedSphereGreenRangeOnModels s
    (associatedSphereGreenRawModel₀₀ s input) (associatedSphereGreenRawModel₁₁ s input)
    (associatedSphereGreenRawModel₁₀ s input) (associatedSphereGreenRawModel₀₁ s input)
    (associatedSphereGreenRawForward s input)
    (associatedSphereGreenRawReverse s input)

/-- Transport the range data along equalities of the four metric bundles
and the corresponding heterogeneous equalities of their partial maps. -/
theorem associatedSphereGreenRangeOnModels_congr
    {source₀ source₁ target₀ target₁ nextSource₀ nextSource₁ nextTarget₀ nextTarget₁ :
      AssociatedSphereNativeMetricBundle s}
    (hs₀ : source₀ = nextSource₀) (hs₁ : source₁ = nextSource₁)
    (ht₀ : target₀ = nextTarget₀) (ht₁ : target₁ = nextTarget₁)
    (graded : associatedSphereGreenGradedOperatorType s source₀ source₁ target₀ target₁)
    (adjoint : associatedSphereGreenGradedOperatorType s target₀ target₁ source₀ source₁)
    (nextGraded : associatedSphereGreenGradedOperatorType s
      nextSource₀ nextSource₁ nextTarget₀ nextTarget₁)
    (nextAdjoint : associatedSphereGreenGradedOperatorType s
      nextTarget₀ nextTarget₁ nextSource₀ nextSource₁)
    (gradedEq : HEq graded nextGraded) (adjointEq : HEq adjoint nextAdjoint)
    (rangeData : AssociatedSphereGreenRangeOnModels s source₀ source₁ target₀ target₁
      graded adjoint) :
    AssociatedSphereGreenRangeOnModels s nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
      nextGraded nextAdjoint := by
  subst nextSource₀ nextSource₁ nextTarget₀ nextTarget₁
  have forwardEq := eq_of_heq gradedEq
  have reverseEq := eq_of_heq adjointEq
  subst nextGraded nextAdjoint
  exact rangeData

/-- The range data on abstract models is the range data of their assembled Green pair. -/
theorem associatedSphereGreenPairRangeOnModels (adjoints : AssociatedSphereGreenAdjoints s)
    (graded : associatedSphereGreenAdjointsForwardType s adjoints)
    (adjoint : associatedSphereGreenAdjointsReverseType s adjoints) :
    AssociatedSphereGreenRangeOnModels s
      (associatedSphereGreenAdjointsModel₀₀ s adjoints)
      (associatedSphereGreenAdjointsModel₁₁ s adjoints)
      (associatedSphereGreenAdjointsModel₁₀ s adjoints)
      (associatedSphereGreenAdjointsModel₀₁ s adjoints)
      (cast (associatedSphereGreenAdjointsForwardTypeEq s adjoints) graded)
      (cast (associatedSphereGreenAdjointsReverseTypeEq s adjoints) adjoint) ↔
    AssociatedSphereGreenRangeData s (AssociatedSphereGreenPair.mk adjoints graded adjoint) := by
  rfl

/-- The recorded forward operator with its four metric bundles explicit. -/
def associatedSphereGreenRecordedForward (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenSelectedModel₀₀ s input) (associatedSphereGreenSelectedModel₁₁ s input)
      (associatedSphereGreenSelectedModel₁₀ s input)
      (associatedSphereGreenSelectedModel₀₁ s input) :=
  cast (associatedSphereGreenAdjointsForwardTypeEq s (associatedSphereGreenAdjointsOfInput s input))
    (associatedSphereGreenSelectedForward s input)

/-- The recorded reverse operator with its four metric bundles explicit. -/
def associatedSphereGreenRecordedReverse (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenSelectedModel₁₀ s input) (associatedSphereGreenSelectedModel₀₁ s input)
      (associatedSphereGreenSelectedModel₀₀ s input)
      (associatedSphereGreenSelectedModel₁₁ s input) :=
  cast (associatedSphereGreenAdjointsReverseTypeEq s (associatedSphereGreenAdjointsOfInput s input))
    (associatedSphereGreenSelectedReverse s input)

/-- The explicit forward transport retains the original chosen operator. -/
theorem associatedSphereGreenRecordedForwardEq (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawForward s input) (associatedSphereGreenRecordedForward s input) :=
  (cast_heq (associatedSphereGreenAdjointsForwardTypeEq s
    (associatedSphereGreenAdjointsOfInput s input))
    (associatedSphereGreenSelectedForward s input)).symm

/-- The explicit reverse transport retains the original chosen adjoint. -/
theorem associatedSphereGreenRecordedReverseEq (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawReverse s input) (associatedSphereGreenRecordedReverse s input) :=
  (cast_heq (associatedSphereGreenAdjointsReverseTypeEq s
    (associatedSphereGreenAdjointsOfInput s input))
    (associatedSphereGreenSelectedReverse s input)).symm

/-- The range certificate transfers from the original chosen models to the recorded pair. -/
theorem associatedSphereGreenSelectedRange (input : AssociatedSphereGreenCoreInput s)
    (rangeData : AssociatedSphereGreenRawRangeData s input) :
    AssociatedSphereGreenRangeData s (associatedSphereGreenPairOfInput s input) := by
  have transferred := associatedSphereGreenRangeOnModels_congr s
    (associatedSphereGreenModelEq₀₀ s input) (associatedSphereGreenModelEq₁₁ s input)
    (associatedSphereGreenModelEq₁₀ s input) (associatedSphereGreenModelEq₀₁ s input)
    (associatedSphereGreenRawForward s input) (associatedSphereGreenRawReverse s input)
    (associatedSphereGreenRecordedForward s input) (associatedSphereGreenRecordedReverse s input)
    (associatedSphereGreenRecordedForwardEq s input)
    (associatedSphereGreenRecordedReverseEq s input)
    rangeData
  apply (associatedSphereGreenPairRangeOnModels s (associatedSphereGreenAdjointsOfInput s input)
    (associatedSphereGreenSelectedForward s input)
    (associatedSphereGreenSelectedReverse s input)).mp
  exact transferred

end GreenProduction

end AtiyahSinger
