/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterGradedClosedPair

/-!
# The graded graph, range and kernel certificates

Transfer the specified graph identities, adjoint, closed ranges and finite kernels
from the original Green pair to the coordinate comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

section KernelParameter

open Bundle ComplexBundle Filter MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct ComplexConjugate Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  tensorTopology sumTopology continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereCotangent lieGroup_orthogonalGroup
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

variable (g : AssociatedSphereGreenSelection s)
  (sums : AssociatedSphereNativeSums s g)
  (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

/-- The forward graph identity required by the comparison. -/
def associatedSphereKernelParameterForwardGraphIdentityExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterClosedGraphPair s g sums coordinates kernel)

/-- The type of the original Green forward graph identity. -/
def associatedSphereKernelParameterForwardGraphIdentityGiven :=
  type_of% (g.graded_spec.2.2.1)

/-- The original Green forward graph identity is the required one. -/
theorem associatedSphereKernelParameterForwardGraphIdentityEq :
    associatedSphereKernelParameterForwardGraphIdentityGiven s g =
      associatedSphereKernelParameterForwardGraphIdentityExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterForwardGraphIdentityGiven
    associatedSphereKernelParameterForwardGraphIdentityExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the forward graph identity. -/
def associatedSphereKernelParameterForwardGraphIdentityStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterClosedGraphPair s g sums coordinates kernel)
      g.graded_spec.2.2.1
      (associatedSphereKernelParameterForwardGraphIdentityEq s g sums coordinates kernel))

/-- The comparison after supplying the forward graph identity. -/
def associatedSphereKernelParameterForwardGraphIdentity :
    PLift (associatedSphereKernelParameterForwardGraphIdentityStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterForwardGraphIdentityStage
    s g sums coordinates kernel).down⟩

/-- The adjoint graph identity required by the comparison. -/
def associatedSphereKernelParameterGraphIdentitiesExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterForwardGraphIdentity s g sums coordinates kernel)

/-- The type of the original Green adjoint graph identity. -/
def associatedSphereKernelParameterGraphIdentitiesGiven :=
  type_of% (g.graded_spec.2.2.2.1)

/-- The original Green adjoint graph identity is the required one. -/
theorem associatedSphereKernelParameterGraphIdentitiesEq :
    associatedSphereKernelParameterGraphIdentitiesGiven s g =
      associatedSphereKernelParameterGraphIdentitiesExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterGraphIdentitiesGiven
    associatedSphereKernelParameterGraphIdentitiesExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the adjoint graph identity. -/
def associatedSphereKernelParameterGraphIdentitiesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterForwardGraphIdentity s g sums coordinates kernel)
      g.graded_spec.2.2.2.1
      (associatedSphereKernelParameterGraphIdentitiesEq s g sums coordinates kernel))

/-- The comparison after supplying the adjoint graph identity. -/
def associatedSphereKernelParameterGraphIdentities :
    PLift (associatedSphereKernelParameterGraphIdentitiesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterGraphIdentitiesStage
    s g sums coordinates kernel).down⟩

/-- The formal adjoint certificate required by the comparison. -/
def associatedSphereKernelParameterClosedGraphsExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterGraphIdentities s g sums coordinates kernel)

/-- The type of the original Green formal adjoint certificate. -/
def associatedSphereKernelParameterClosedGraphsGiven :=
  type_of% (g.graded_spec.2.2.2.2.1)

/-- The original Green formal adjoint certificate is the required one. -/
theorem associatedSphereKernelParameterClosedGraphsEq :
    associatedSphereKernelParameterClosedGraphsGiven s g =
      associatedSphereKernelParameterClosedGraphsExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterClosedGraphsGiven
    associatedSphereKernelParameterClosedGraphsExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the formal adjoint certificate. -/
def associatedSphereKernelParameterClosedGraphsStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterGraphIdentities s g sums coordinates kernel)
      g.graded_spec.2.2.2.2.1
      (associatedSphereKernelParameterClosedGraphsEq s g sums coordinates kernel))

/-- The comparison after supplying the formal adjoint certificate. -/
def associatedSphereKernelParameterClosedGraphs :
    PLift (associatedSphereKernelParameterClosedGraphsStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterClosedGraphsStage
    s g sums coordinates kernel).down⟩

/-- The forward closed range certificate required by the comparison. -/
def associatedSphereKernelParameterForwardClosedRangeExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterClosedGraphs s g sums coordinates kernel)

/-- The type of the original Green forward closed range certificate. -/
def associatedSphereKernelParameterForwardClosedRangeGiven :=
  type_of% (g.graded_spec.2.2.2.2.2.2.2.1)

/-- The original Green forward closed range certificate is the required one. -/
theorem associatedSphereKernelParameterForwardClosedRangeEq :
    associatedSphereKernelParameterForwardClosedRangeGiven s g =
      associatedSphereKernelParameterForwardClosedRangeExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterForwardClosedRangeGiven
    associatedSphereKernelParameterForwardClosedRangeExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the forward closed range certificate. -/
def associatedSphereKernelParameterForwardClosedRangeStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterClosedGraphs s g sums coordinates kernel)
      g.graded_spec.2.2.2.2.2.2.2.1
      (associatedSphereKernelParameterForwardClosedRangeEq s g sums coordinates kernel))

/-- The comparison after supplying the forward closed range certificate. -/
def associatedSphereKernelParameterForwardClosedRange :
    PLift (associatedSphereKernelParameterForwardClosedRangeStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterForwardClosedRangeStage
    s g sums coordinates kernel).down⟩

/-- The adjoint closed range certificate required by the comparison. -/
def associatedSphereKernelParameterClosedRangesExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterForwardClosedRange s g sums coordinates kernel)

/-- The type of the original Green adjoint closed range certificate. -/
def associatedSphereKernelParameterClosedRangesGiven :=
  type_of% (g.graded_spec.2.2.2.2.2.2.2.2.2.1)

/-- The original Green adjoint closed range certificate is the required one. -/
theorem associatedSphereKernelParameterClosedRangesEq :
    associatedSphereKernelParameterClosedRangesGiven s g =
      associatedSphereKernelParameterClosedRangesExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterClosedRangesGiven
    associatedSphereKernelParameterClosedRangesExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the adjoint closed range certificate. -/
def associatedSphereKernelParameterClosedRangesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterForwardClosedRange s g sums coordinates kernel)
      g.graded_spec.2.2.2.2.2.2.2.2.2.1
      (associatedSphereKernelParameterClosedRangesEq s g sums coordinates kernel))

/-- The comparison after supplying the adjoint closed range certificate. -/
def associatedSphereKernelParameterClosedRanges :
    PLift (associatedSphereKernelParameterClosedRangesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterClosedRangesStage
    s g sums coordinates kernel).down⟩

/-- The forward finite kernel certificate required by the comparison. -/
def associatedSphereKernelParameterForwardFiniteKernelExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterClosedRanges s g sums coordinates kernel)

/-- The type of the original Green forward finite kernel certificate. -/
def associatedSphereKernelParameterForwardFiniteKernelGiven :=
  type_of% (g.graded_spec.2.2.2.2.2.2.2.2.1)

/-- The original Green forward finite kernel certificate is the required one. -/
theorem associatedSphereKernelParameterForwardFiniteKernelEq :
    associatedSphereKernelParameterForwardFiniteKernelGiven s g =
      associatedSphereKernelParameterForwardFiniteKernelExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterForwardFiniteKernelGiven
    associatedSphereKernelParameterForwardFiniteKernelExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the forward finite kernel certificate. -/
def associatedSphereKernelParameterForwardFiniteKernelStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterClosedRanges s g sums coordinates kernel)
      g.graded_spec.2.2.2.2.2.2.2.2.1
      (associatedSphereKernelParameterForwardFiniteKernelEq s g sums coordinates kernel))

/-- The comparison after supplying the forward finite kernel certificate. -/
def associatedSphereKernelParameterForwardFiniteKernel :
    PLift (associatedSphereKernelParameterForwardFiniteKernelStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterForwardFiniteKernelStage
    s g sums coordinates kernel).down⟩

/-- The adjoint finite kernel certificate required by the comparison. -/
def associatedSphereKernelParameterRangesAndKernelsExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterForwardFiniteKernel s g sums coordinates kernel)

/-- The type of the original Green adjoint finite kernel certificate. -/
def associatedSphereKernelParameterRangesAndKernelsGiven :=
  type_of% (g.graded_spec.2.2.2.2.2.2.2.2.2.2.1)

/-- The original Green adjoint finite kernel certificate is the required one. -/
theorem associatedSphereKernelParameterRangesAndKernelsEq :
    associatedSphereKernelParameterRangesAndKernelsGiven s g =
      associatedSphereKernelParameterRangesAndKernelsExpected s g sums coordinates kernel := by
  delta associatedSphereKernelParameterRangesAndKernelsGiven
    associatedSphereKernelParameterRangesAndKernelsExpected approximationComparisonPremise
  rfl

/-- The proposition and proof after supplying the adjoint finite kernel certificate. -/
def associatedSphereKernelParameterRangesAndKernelsStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterForwardFiniteKernel s g sums coordinates kernel)
      g.graded_spec.2.2.2.2.2.2.2.2.2.2.1
      (associatedSphereKernelParameterRangesAndKernelsEq s g sums coordinates kernel))

/-- The comparison after supplying the original Green range and kernel certificates. -/
def associatedSphereKernelParameterRangesAndKernels :
    PLift (associatedSphereKernelParameterRangesAndKernelsStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterRangesAndKernelsStage
    s g sums coordinates kernel).down⟩

end KernelParameter

end AtiyahSinger
