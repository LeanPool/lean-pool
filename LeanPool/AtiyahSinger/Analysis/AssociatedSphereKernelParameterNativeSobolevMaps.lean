/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterRealizations

/-!
# Native Sobolev maps for the kernel index comparison

Apply the prescribed first-order and zero-order smooth inclusions on the two
native sums in separate stages.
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

/-- The remaining comparison and its proof at this stage. -/
def associatedSphereKernelParameterNativePositiveOneComparisonStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (PLift.up ((associatedSphereKernelParameterNativeSums s g sums coordinates kernel).down
    (associatedSphereKernelParameterNativePositiveOne s g sums)))

/-- The comparison with the positive first-order native Sobolev map. -/
def associatedSphereKernelParameterNativePositiveOneComparison :
    PLift (associatedSphereKernelParameterNativePositiveOneComparisonStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterNativePositiveOneComparisonStage
      s g sums coordinates kernel).down⟩

/-- The remaining comparison and its proof at this stage. -/
def associatedSphereKernelParameterNativeNegativeOneComparisonStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (PLift.up ((associatedSphereKernelParameterNativePositiveOneComparison
      s g sums coordinates kernel).down
    (associatedSphereKernelParameterNativeNegativeOne s g sums)))

/-- The comparison with both first-order native Sobolev maps. -/
def associatedSphereKernelParameterNativeNegativeOneComparison :
    PLift (associatedSphereKernelParameterNativeNegativeOneComparisonStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterNativeNegativeOneComparisonStage
      s g sums coordinates kernel).down⟩

/-- The remaining comparison and its proof at this stage. -/
def associatedSphereKernelParameterNativePositiveZeroComparisonStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (PLift.up ((associatedSphereKernelParameterNativeNegativeOneComparison
      s g sums coordinates kernel).down
    (associatedSphereKernelParameterNativePositiveZero s g sums)))

/-- The comparison with both first-order and the positive zero-order map. -/
def associatedSphereKernelParameterNativePositiveZeroComparison :
    PLift (associatedSphereKernelParameterNativePositiveZeroComparisonStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterNativePositiveZeroComparisonStage
      s g sums coordinates kernel).down⟩

/-- The remaining comparison and its proof at this stage. -/
def associatedSphereKernelParameterNativeSobolevMapsStage : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (PLift.up ((associatedSphereKernelParameterNativePositiveZeroComparison
      s g sums coordinates kernel).down
    (associatedSphereKernelParameterNativeNegativeZero s g sums)))

/-- The corner-index comparison on the fixed realizations and native Sobolev maps. -/
def associatedSphereKernelParameterNativeSobolevMaps :
    PLift (associatedSphereKernelParameterNativeSobolevMapsStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterNativeSobolevMapsStage s g sums coordinates kernel).down⟩

end AtiyahSinger
