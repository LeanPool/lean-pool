/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelData

/-!
# The four fixed coordinates of the associated-sphere kernel comparison

The coordinate and kernel witnesses retain the original even and odd
Sobolev equivalences. Name these four prescribed projections once.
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

/-- The normed space structure supplied by a prescribed Sobolev coordinate. -/
structure AssociatedSphereCoordinateCarrier where
  /-- The underlying vector space. -/
  carrier : Type*
  /-- Its selected norm. -/
  additive : NormedAddCommGroup carrier
  /-- Its selected complex normed-space structure. -/
  scalar : letI := additive; NormedSpace ℂ carrier

/-- Recover the source carrier of a family of coordinate equivalences. -/
def associatedSphereCoordinateSourceCarrier {Witness Source Target : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (_coordinate : Witness → Source ≃L[ℂ] Target) : AssociatedSphereCoordinateCarrier :=
  ⟨Source, inferInstance, inferInstance⟩

/-- Recover the target carrier of a family of coordinate equivalences. -/
def associatedSphereCoordinateTargetCarrier {Witness Source Target : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℂ Source]
    [NormedAddCommGroup Target] [NormedSpace ℂ Target]
    (_coordinate : Witness → Source ≃L[ℂ] Target) : AssociatedSphereCoordinateCarrier :=
  ⟨Target, inferInstance, inferInstance⟩

/-- The continuous linear equivalence type on the two specified normed carriers. -/
def associatedSphereCoordinateEquivType (source target : AssociatedSphereCoordinateCarrier) :
    Type _ :=
  letI := source.additive
  letI := source.scalar
  letI := target.additive
  letI := target.scalar
  source.carrier ≃L[ℂ] target.carrier

/-- The native positive first-order Sobolev carrier appearing in the witness. -/
def associatedSphereKernelPositiveSourceCarrier :=
  associatedSphereCoordinateSourceCarrier
    (fun data : AssociatedSphereCoordinateWitness s g sums ↦ data.phiPlus)

/-- The native negative first-order Sobolev carrier appearing in the witness. -/
def associatedSphereKernelNegativeSourceCarrier :=
  associatedSphereCoordinateSourceCarrier
    (fun data : AssociatedSphereKernelWitness s g sums ↦ data.phiMinus)

/-- The native positive zero-order Sobolev carrier appearing in the witness. -/
def associatedSphereKernelPositiveTargetCarrier :=
  associatedSphereCoordinateSourceCarrier
    (fun data : AssociatedSphereKernelWitness s g sums ↦ data.psiPlus)

/-- The native negative zero-order Sobolev carrier appearing in the witness. -/
def associatedSphereKernelNegativeTargetCarrier :=
  associatedSphereCoordinateSourceCarrier
    (fun data : AssociatedSphereCoordinateWitness s g sums ↦ data.psiMinus)

/-- The positive first-order corner coordinate carrier. -/
def associatedSphereKernelPositiveSourceCornerCarrier :=
  associatedSphereCoordinateTargetCarrier
    (fun data : AssociatedSphereCoordinateWitness s g sums ↦ data.phiPlus)

/-- The negative first-order corner coordinate carrier. -/
def associatedSphereKernelNegativeSourceCornerCarrier :=
  associatedSphereCoordinateTargetCarrier
    (fun data : AssociatedSphereKernelWitness s g sums ↦ data.phiMinus)

/-- The positive zero-order corner coordinate carrier. -/
def associatedSphereKernelPositiveTargetCornerCarrier :=
  associatedSphereCoordinateTargetCarrier
    (fun data : AssociatedSphereKernelWitness s g sums ↦ data.psiPlus)

/-- The negative zero-order corner coordinate carrier. -/
def associatedSphereKernelNegativeTargetCornerCarrier :=
  associatedSphereCoordinateTargetCarrier
    (fun data : AssociatedSphereCoordinateWitness s g sums ↦ data.psiMinus)

/-- The prescribed forward first-order coordinate equivalence. -/
def associatedSphereKernelPositiveSourceEquiv : associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveSourceCarrier s g sums)
    (associatedSphereKernelPositiveSourceCornerCarrier s g sums) := coordinates.phiPlus

/-- The prescribed reverse first-order coordinate equivalence. -/
def associatedSphereKernelNegativeSourceEquiv : associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeSourceCarrier s g sums)
    (associatedSphereKernelNegativeSourceCornerCarrier s g sums) := kernel.phiMinus

/-- The prescribed reverse zero-order coordinate equivalence. -/
def associatedSphereKernelPositiveTargetEquiv : associatedSphereCoordinateEquivType
    (associatedSphereKernelPositiveTargetCarrier s g sums)
    (associatedSphereKernelPositiveTargetCornerCarrier s g sums) := kernel.psiPlus

/-- The prescribed forward zero-order coordinate equivalence. -/
def associatedSphereKernelNegativeTargetEquiv : associatedSphereCoordinateEquivType
    (associatedSphereKernelNegativeTargetCarrier s g sums)
    (associatedSphereKernelNegativeTargetCornerCarrier s g sums) := coordinates.psiMinus

end AtiyahSinger
