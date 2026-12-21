/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterCoordinateRealizations
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterPairedGeometry

/-!
# Fredholm index pair for the associated-sphere cutoff

The literal metric adjoint and the forward cutoff retain opposite Fredholm
indices under the four fixed Sobolev coordinate equivalences.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

section KernelParameter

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

local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}

local notation "PositiveSourceNativeSpace" => associatedSphereKernelPositiveSourceCarrier s g sums
local notation "NegativeTargetNativeSpace" => associatedSphereKernelNegativeTargetCarrier s g sums
local notation "NegativeSourceNativeSpace" => associatedSphereKernelNegativeSourceCarrier s g sums
local notation "PositiveTargetNativeSpace" => associatedSphereKernelPositiveTargetCarrier s g sums
local notation "PositiveSourceCornerSpace" =>
  associatedSphereKernelPositiveSourceCornerCarrier s g sums
local notation "NegativeTargetCornerSpace" =>
  associatedSphereKernelNegativeTargetCornerCarrier s g sums
local notation "NegativeSourceCornerSpace" =>
  associatedSphereKernelNegativeSourceCornerCarrier s g sums
local notation "PositiveTargetCornerSpace" =>
  associatedSphereKernelPositiveTargetCornerCarrier s g sums

/-- The two chosen coordinate realizations are Fredholm and have index sum zero. -/
def AssociatedSphereKernelPairedIndexAt (ε : Eps) : Prop :=
  @HasNativeCoordinateConjugateIndexPair
    (PositiveSourceNativeSpace).carrier (NegativeTargetNativeSpace).carrier
    (NegativeSourceNativeSpace).carrier (PositiveTargetNativeSpace).carrier
    (PositiveSourceCornerSpace).carrier (NegativeTargetCornerSpace).carrier
    (NegativeSourceCornerSpace).carrier (PositiveTargetCornerSpace).carrier
    (PositiveSourceNativeSpace).additive (PositiveSourceNativeSpace).scalar
    (NegativeTargetNativeSpace).additive (NegativeTargetNativeSpace).scalar
    (NegativeSourceNativeSpace).additive (NegativeSourceNativeSpace).scalar
    (PositiveTargetNativeSpace).additive (PositiveTargetNativeSpace).scalar
    (PositiveSourceCornerSpace).additive (PositiveSourceCornerSpace).scalar
    (NegativeTargetCornerSpace).additive (NegativeTargetCornerSpace).scalar
    (NegativeSourceCornerSpace).additive (NegativeSourceCornerSpace).scalar
    (PositiveTargetCornerSpace).additive (PositiveTargetCornerSpace).scalar
    (associatedSphereKernelPositiveSourceEquiv s g sums coordinates)
    (associatedSphereKernelNegativeTargetEquiv s g sums coordinates)
    (associatedSphereKernelNegativeSourceEquiv s g sums kernel)
    (associatedSphereKernelPositiveTargetEquiv s g sums kernel)
    (associatedSphereKernelNativeRealizationAt s g sums ε)
    (associatedSphereKernelAdjointNativeRealizationAt s g sums ε)

private def associatedSphereKernelParameterNativePair (ε : Eps)
    (elliptic : AssociatedSphereKernelCutoffEllipticAt s g sums ε) :=
  PLift.up ((associatedSphereKernelParameterPairedPresentation s g sums ε).down elliptic)

/-- Ellipticity of the selected cutoff implies the paired Fredholm index identity. -/
theorem associatedSphereKernelParameterPairedIndex (ε : Eps)
    (elliptic : AssociatedSphereKernelCutoffEllipticAt s g sums ε) :
    AssociatedSphereKernelPairedIndexAt s g sums coordinates kernel ε := by
  let nativePair := associatedSphereKernelParameterNativePair s g sums ε elliptic
  exact @hasNativeCoordinateConjugateIndexPair
    (PositiveSourceNativeSpace).carrier (NegativeTargetNativeSpace).carrier
    (NegativeSourceNativeSpace).carrier (PositiveTargetNativeSpace).carrier
    (PositiveSourceCornerSpace).carrier (NegativeTargetCornerSpace).carrier
    (NegativeSourceCornerSpace).carrier (PositiveTargetCornerSpace).carrier
    (PositiveSourceNativeSpace).additive (PositiveSourceNativeSpace).scalar
    (NegativeTargetNativeSpace).additive (NegativeTargetNativeSpace).scalar
    (NegativeSourceNativeSpace).additive (NegativeSourceNativeSpace).scalar
    (PositiveTargetNativeSpace).additive (PositiveTargetNativeSpace).scalar
    (PositiveSourceCornerSpace).additive (PositiveSourceCornerSpace).scalar
    (NegativeTargetCornerSpace).additive (NegativeTargetCornerSpace).scalar
    (NegativeSourceCornerSpace).additive (NegativeSourceCornerSpace).scalar
    (PositiveTargetCornerSpace).additive (PositiveTargetCornerSpace).scalar
    (associatedSphereKernelPositiveSourceEquiv s g sums coordinates)
    (associatedSphereKernelNegativeTargetEquiv s g sums coordinates)
    (associatedSphereKernelNegativeSourceEquiv s g sums kernel)
    (associatedSphereKernelPositiveTargetEquiv s g sums kernel)
    (associatedSphereKernelNativeRealizationAt s g sums ε)
    (associatedSphereKernelAdjointNativeRealizationAt s g sums ε)
    nativePair.down.1.1 nativePair.down.1.2 nativePair.down.2

end KernelParameter

end AtiyahSinger
