/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterCornerCompletions

/-!
# Specialize the approximation comparison to the fixed Sobolev coordinates

Apply the four identified equivalences in separate stages before elaborating
any native corner estimates.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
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

variable (g : AssociatedSphereGreenSelection s)
  (sums : AssociatedSphereNativeSums s g)
  (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

/-- The coordinate type of the next stage of a dependent comparison. -/
def approximationComparisonCoordinateType {Coordinate : Type*} {Conclusion : Coordinate → Prop}
    (_comparison : PLift (∀ coordinate, Conclusion coordinate)) : Type _ := Coordinate

universe coordinateUniverse

/-- Specialize a comparison using an explicit identification of the coordinate type. -/
def specializeApproximationCoordinate {Coordinate Given : Type coordinateUniverse}
    {Conclusion : Coordinate → Prop} (comparison : PLift (∀ coordinate, Conclusion coordinate))
    (coordinate : Given) (carrierEq : Given = Coordinate) :
    PLift (Conclusion (cast carrierEq coordinate)) :=
  ⟨comparison.down (cast carrierEq coordinate)⟩

/-- The type of the next prescribed coordinate in the fixed comparison. -/
def associatedSphereKernelCornerIndexPositiveSourceExpectedType :=
  approximationComparisonCoordinateType
    (associatedSphereKernelCornerIndexPrefix s g sums kernel)

/-- A comparison stage carries its proposition separately from the proof. -/
def AssociatedSphereKernelComparisonStage : Type := PSigma (fun statement : Prop ↦ statement)

/-- The remaining dependent proposition of a comparison stage. -/
def AssociatedSphereKernelComparisonStage.statement
    (stage : AssociatedSphereKernelComparisonStage) : Prop := stage.1

/-- The proof recorded in the comparison stage. -/
theorem AssociatedSphereKernelComparisonStage.down (stage : AssociatedSphereKernelComparisonStage) :
    stage.statement := stage.2

/-- Record the proposition of a specialized comparison without re-elaborating its proof. -/
def associatedSphereKernelComparisonStage {statement : Prop} (value : PLift statement) :
    AssociatedSphereKernelComparisonStage := ⟨statement, value.down⟩

/-- The comparison accepts the prescribed positive first-order coordinate carrier. -/
theorem associatedSphereKernelCornerIndexPositiveSourceTypeEq :
    associatedSphereCoordinateEquivType
      (associatedSphereKernelPositiveSourceCarrier s g sums)
      (associatedSphereKernelPositiveSourceCanonicalCorner s g) =
    associatedSphereKernelCornerIndexPositiveSourceExpectedType s g sums kernel := by
  delta associatedSphereKernelCornerIndexPositiveSourceExpectedType
    approximationComparisonCoordinateType associatedSphereCoordinateEquivType
    associatedSphereKernelPositiveSourceCanonicalCorner
  rfl

/-- The comparison with the prescribed positive first-order coordinate fixed. -/
def associatedSphereKernelCornerIndexPositiveSource :=
  specializeApproximationCoordinate (associatedSphereKernelCornerIndexPrefix s g sums kernel)
    (associatedSphereKernelPositiveSourceIndexCoordinate s g sums coordinates)
    (associatedSphereKernelCornerIndexPositiveSourceTypeEq s g sums kernel)

/-- The type of the next prescribed coordinate in the fixed comparison. -/
def associatedSphereKernelCornerIndexNegativeSourceExpectedType :=
  approximationComparisonCoordinateType
    (associatedSphereKernelCornerIndexPositiveSource s g sums coordinates kernel)

/-- The comparison accepts the prescribed negative first-order coordinate carrier. -/
theorem associatedSphereKernelCornerIndexNegativeSourceTypeEq :
    associatedSphereCoordinateEquivType
      (associatedSphereKernelNegativeSourceCarrier s g sums)
      (associatedSphereKernelNegativeSourceCanonicalCorner s g) =
    associatedSphereKernelCornerIndexNegativeSourceExpectedType s g sums coordinates kernel := by
  delta associatedSphereKernelCornerIndexNegativeSourceExpectedType
    approximationComparisonCoordinateType associatedSphereCoordinateEquivType
    associatedSphereKernelNegativeSourceCanonicalCorner
  rfl

/-- The remaining comparison after this prescribed coordinate. -/
def associatedSphereKernelCornerIndexNegativeSourceStage : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationCoordinate
    (associatedSphereKernelCornerIndexPositiveSource s g sums coordinates kernel)
    (associatedSphereKernelNegativeSourceIndexCoordinate s g sums kernel)
    (associatedSphereKernelCornerIndexNegativeSourceTypeEq s g sums coordinates kernel))

/-- The comparison with the prescribed negative first-order coordinate fixed. -/
def associatedSphereKernelCornerIndexNegativeSource :
    PLift (associatedSphereKernelCornerIndexNegativeSourceStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelCornerIndexNegativeSourceStage
    s g sums coordinates kernel).down⟩

/-- The type of the next prescribed coordinate in the fixed comparison. -/
def associatedSphereKernelCornerIndexPositiveTargetExpectedType :=
  approximationComparisonCoordinateType
    (associatedSphereKernelCornerIndexNegativeSource s g sums coordinates kernel)

/-- The comparison accepts the prescribed positive zero-order coordinate carrier. -/
theorem associatedSphereKernelCornerIndexPositiveTargetTypeEq :
    associatedSphereCoordinateEquivType
      (associatedSphereKernelPositiveTargetCarrier s g sums)
      (associatedSphereKernelPositiveTargetCanonicalCorner s g) =
    associatedSphereKernelCornerIndexPositiveTargetExpectedType s g sums coordinates kernel := by
  delta associatedSphereKernelCornerIndexPositiveTargetExpectedType
    approximationComparisonCoordinateType associatedSphereCoordinateEquivType
    associatedSphereKernelPositiveTargetCanonicalCorner
  rfl

/-- The remaining comparison after this prescribed coordinate. -/
def associatedSphereKernelCornerIndexPositiveTargetStage : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationCoordinate
    (associatedSphereKernelCornerIndexNegativeSource s g sums coordinates kernel)
    (associatedSphereKernelPositiveTargetIndexCoordinate s g sums kernel)
    (associatedSphereKernelCornerIndexPositiveTargetTypeEq s g sums coordinates kernel))

/-- The comparison with the prescribed positive zero-order coordinate fixed. -/
def associatedSphereKernelCornerIndexPositiveTarget :
    PLift (associatedSphereKernelCornerIndexPositiveTargetStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelCornerIndexPositiveTargetStage
    s g sums coordinates kernel).down⟩

/-- The type of the next prescribed coordinate in the fixed comparison. -/
def associatedSphereKernelCornerIndexNegativeTargetExpectedType :=
  approximationComparisonCoordinateType
    (associatedSphereKernelCornerIndexPositiveTarget s g sums coordinates kernel)

/-- The comparison accepts the prescribed negative zero-order coordinate carrier. -/
theorem associatedSphereKernelCornerIndexNegativeTargetTypeEq :
    associatedSphereCoordinateEquivType
      (associatedSphereKernelNegativeTargetCarrier s g sums)
      (associatedSphereKernelNegativeTargetCanonicalCorner s g) =
    associatedSphereKernelCornerIndexNegativeTargetExpectedType s g sums coordinates kernel := by
  delta associatedSphereKernelCornerIndexNegativeTargetExpectedType
    approximationComparisonCoordinateType associatedSphereCoordinateEquivType
    associatedSphereKernelNegativeTargetCanonicalCorner
  rfl

/-- The remaining comparison after this prescribed coordinate. -/
def associatedSphereKernelCornerIndexFixedCoordinatesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationCoordinate
    (associatedSphereKernelCornerIndexPositiveTarget s g sums coordinates kernel)
    (associatedSphereKernelNegativeTargetIndexCoordinate s g sums coordinates)
    (associatedSphereKernelCornerIndexNegativeTargetTypeEq s g sums coordinates kernel))

/-- The comparison with the prescribed negative zero-order coordinate fixed. -/
def associatedSphereKernelCornerIndexFixedCoordinates :
    PLift (associatedSphereKernelCornerIndexFixedCoordinatesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelCornerIndexFixedCoordinatesStage
    s g sums coordinates kernel).down⟩

end AtiyahSinger
