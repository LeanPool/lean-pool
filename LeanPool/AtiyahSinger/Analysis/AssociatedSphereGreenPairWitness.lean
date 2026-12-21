/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenAdjointWitness

/-!
# The selected signed Green pair

Assemble the signed graded Green operators over the same native models and
exact horizontal and vertical adjoints selected from the common certificate.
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
local instance greenPairWitnessSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenPairWitnessSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenPairWitnessBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenPairWitnessBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenPairWitnessSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenPairWitnessSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenPairWitnessBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenPairWitnessBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenPairWitnessSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenPairWitnessSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenPairWitnessBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenPairWitnessBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenPairWitnessSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenPairWitnessSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenPairWitnessSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenPairWitnessTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenPairWitnessSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenPairWitnessTargetTargetCornerTopology :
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


/-- The type of the forward operator field of the signed-pair constructor. -/
def associatedSphereGreenPairForwardCarrier {Source Target Result : Type*}
    (_constructor : Source → Target → Result) : Type _ := Source

/-- The type of the reverse operator field of the signed-pair constructor. -/
def associatedSphereGreenPairReverseCarrier {Source Target Result : Type*}
    (_constructor : Source → Target → Result) : Type _ := Target

/-- The signed-pair constructor with its native adjunction record fixed. -/
def associatedSphereGreenPairPrefix (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[AssociatedSphereGreenPair.mk (associatedSphereGreenAdjointsOfInput s input)]

/-- The forward operator carrier on the prescribed adjoint record. -/
def associatedSphereGreenAdjointsForwardType (adjoints : AssociatedSphereGreenAdjoints s) :=
  sphereContext%[associatedSphereGreenPairForwardCarrier (AssociatedSphereGreenPair.mk adjoints)]

/-- The forward operator carrier of the selected Green data. -/
def associatedSphereGreenForwardType (input : AssociatedSphereGreenCoreInput s) :=
  associatedSphereGreenAdjointsForwardType s (associatedSphereGreenAdjointsOfInput s input)

/-- The reverse operator carrier on the prescribed adjoint record. -/
def associatedSphereGreenAdjointsReverseType (adjoints : AssociatedSphereGreenAdjoints s) :=
  sphereContext%[associatedSphereGreenPairReverseCarrier (AssociatedSphereGreenPair.mk adjoints)]

/-- The reverse operator carrier of the selected Green data. -/
def associatedSphereGreenReverseType (input : AssociatedSphereGreenCoreInput s) :=
  associatedSphereGreenAdjointsReverseType s (associatedSphereGreenAdjointsOfInput s input)

/-- A native smooth bundle together with its Hermitian metric. -/
abbrev AssociatedSphereNativeMetricBundle
    (_seed : AssociatedSpherePositiveSeed S μ u v) : Type _ :=
  sphereContext%[Σ native : SmoothFiniteComplexBundle (n := n + r) Z,
    letI := modelTopology (EuclideanSpace ℂ (Fin native.rank)) native.Fiber
    SmoothHermitianMetric (n := n + r) (r := native.rank) native.Fiber]

/-- The linear partial-map type between the two specified Hilbert sums. -/
def associatedSphereGreenGradedOperatorType
    (source₀ source₁ target₀ target₁ : AssociatedSphereNativeMetricBundle s) : Type _ :=
  sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin source₀.1.rank)) source₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin source₁.1.rank)) source₁.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₀.1.rank)) target₀.1.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin target₁.1.rank)) target₁.1.Fiber
    WithLp 2 (source₀.2.L2SectionSpace η × source₁.2.L2SectionSpace η) →ₗ.[ℂ]
      WithLp 2 (target₀.2.L2SectionSpace η × target₁.2.L2SectionSpace η)]

/-- The native bundle and metric chosen in corner ₀₀. -/
def associatedSphereGreenRawModel₀₀ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨(associatedSphereGreenModelsOfInput s input).model₀₀.bundle,
    (associatedSphereGreenModelsOfInput s input).model₀₀.metric⟩]

/-- The native bundle and metric in the adjoint record at corner ₀₀. -/
def associatedSphereGreenAdjointsModel₀₀ (adjoints : AssociatedSphereGreenAdjoints s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨adjoints.native₀₀, adjoints.nativeMetric₀₀⟩]

/-- The native model in the selected adjoint record at corner ₀₀. -/
def associatedSphereGreenSelectedModel₀₀ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  associatedSphereGreenAdjointsModel₀₀ s (associatedSphereGreenAdjointsOfInput s input)

/-- The recorded native model in corner ₀₀ is the original selected model. -/
theorem associatedSphereGreenModelEq₀₀ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawModel₀₀ s input = associatedSphereGreenSelectedModel₀₀ s input := rfl

/-- The native bundle and metric chosen in corner ₁₀. -/
def associatedSphereGreenRawModel₁₀ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨(associatedSphereGreenModelsOfInput s input).model₁₀.bundle,
    (associatedSphereGreenModelsOfInput s input).model₁₀.metric⟩]

/-- The native bundle and metric in the adjoint record at corner ₁₀. -/
def associatedSphereGreenAdjointsModel₁₀ (adjoints : AssociatedSphereGreenAdjoints s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨adjoints.native₁₀, adjoints.nativeMetric₁₀⟩]

/-- The native model in the selected adjoint record at corner ₁₀. -/
def associatedSphereGreenSelectedModel₁₀ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  associatedSphereGreenAdjointsModel₁₀ s (associatedSphereGreenAdjointsOfInput s input)

/-- The recorded native model in corner ₁₀ is the original selected model. -/
theorem associatedSphereGreenModelEq₁₀ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawModel₁₀ s input = associatedSphereGreenSelectedModel₁₀ s input := rfl

/-- The native bundle and metric chosen in corner ₀₁. -/
def associatedSphereGreenRawModel₀₁ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨(associatedSphereGreenModelsOfInput s input).model₀₁.bundle,
    (associatedSphereGreenModelsOfInput s input).model₀₁.metric⟩]

/-- The native bundle and metric in the adjoint record at corner ₀₁. -/
def associatedSphereGreenAdjointsModel₀₁ (adjoints : AssociatedSphereGreenAdjoints s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨adjoints.native₀₁, adjoints.nativeMetric₀₁⟩]

/-- The native model in the selected adjoint record at corner ₀₁. -/
def associatedSphereGreenSelectedModel₀₁ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  associatedSphereGreenAdjointsModel₀₁ s (associatedSphereGreenAdjointsOfInput s input)

/-- The recorded native model in corner ₀₁ is the original selected model. -/
theorem associatedSphereGreenModelEq₀₁ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawModel₀₁ s input = associatedSphereGreenSelectedModel₀₁ s input := rfl

/-- The native bundle and metric chosen in corner ₁₁. -/
def associatedSphereGreenRawModel₁₁ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨(associatedSphereGreenModelsOfInput s input).model₁₁.bundle,
    (associatedSphereGreenModelsOfInput s input).model₁₁.metric⟩]

/-- The native bundle and metric in the adjoint record at corner ₁₁. -/
def associatedSphereGreenAdjointsModel₁₁ (adjoints : AssociatedSphereGreenAdjoints s) :
    AssociatedSphereNativeMetricBundle s :=
  sphereContext%[⟨adjoints.native₁₁, adjoints.nativeMetric₁₁⟩]

/-- The native model in the selected adjoint record at corner ₁₁. -/
def associatedSphereGreenSelectedModel₁₁ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereNativeMetricBundle s :=
  associatedSphereGreenAdjointsModel₁₁ s (associatedSphereGreenAdjointsOfInput s input)

/-- The recorded native model in corner ₁₁ is the original selected model. -/
theorem associatedSphereGreenModelEq₁₁ (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenRawModel₁₁ s input = associatedSphereGreenSelectedModel₁₁ s input := rfl

/-- The forward graded operator selected from the common kernel certificate. -/
def associatedSphereGreenRawForward (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenRawModel₀₀ s input) (associatedSphereGreenRawModel₁₁ s input)
      (associatedSphereGreenRawModel₁₀ s input) (associatedSphereGreenRawModel₀₁ s input) :=
  (associatedSphereGreenGradedDataOfInput s input).first

/-- The formal adjoint selected from the common kernel certificate. -/
def associatedSphereGreenRawReverse (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenRawModel₁₀ s input) (associatedSphereGreenRawModel₀₁ s input)
      (associatedSphereGreenRawModel₀₀ s input) (associatedSphereGreenRawModel₁₁ s input) :=
  (associatedSphereGreenGradedDataOfInput s input).second

/-- The forward carrier is the partial-map type on the recorded native models. -/
theorem associatedSphereGreenAdjointsForwardTypeEq
    (adjoints : AssociatedSphereGreenAdjoints s) :
    associatedSphereGreenAdjointsForwardType s adjoints = associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenAdjointsModel₀₀ s adjoints)
      (associatedSphereGreenAdjointsModel₁₁ s adjoints)
      (associatedSphereGreenAdjointsModel₁₀ s adjoints)
      (associatedSphereGreenAdjointsModel₀₁ s adjoints) := rfl

/-- The reverse carrier is the partial-map type on the recorded native models. -/
theorem associatedSphereGreenAdjointsReverseTypeEq
    (adjoints : AssociatedSphereGreenAdjoints s) :
    associatedSphereGreenAdjointsReverseType s adjoints = associatedSphereGreenGradedOperatorType s
      (associatedSphereGreenAdjointsModel₁₀ s adjoints)
      (associatedSphereGreenAdjointsModel₀₁ s adjoints)
      (associatedSphereGreenAdjointsModel₀₀ s adjoints)
      (associatedSphereGreenAdjointsModel₁₁ s adjoints) := rfl

/-- The selected forward operator on the identical recorded Hilbert sums. -/
def associatedSphereGreenSelectedForward (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenForwardType s input :=
  associatedSphereGreenRawForward s input

/-- The selected reverse operator on the identical recorded Hilbert sums. -/
def associatedSphereGreenSelectedReverse (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenReverseType s input :=
  associatedSphereGreenRawReverse s input

/-- The original signed graded pair on the selected native adjunction record. -/
def associatedSphereGreenPairOfInput (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenPair s :=
  associatedSphereGreenPairPrefix s input
    (associatedSphereGreenSelectedForward s input) (associatedSphereGreenSelectedReverse s input)


end GreenProduction

end AtiyahSinger
