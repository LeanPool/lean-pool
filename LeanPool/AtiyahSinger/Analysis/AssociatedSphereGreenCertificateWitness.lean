/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenJointGraphs
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRawRangeExtraction

/-!
# Green graded-graph certificates

Assemble the signed Green pair over the fixed native adjoints with its
closed graph, range and index certificates.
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

private theorem associatedSphereGreenRangeTransfer (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenJointTail s input →
      AssociatedSphereGreenRangeData s (associatedSphereGreenPairOfInput s input) :=
  fun joint ↦ associatedSphereGreenSelectedRange s input
    (associatedSphereGreenRawRangeTransfer s input joint)

private def associatedSphereGreenCertificateOfInput (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenCertificate s :=
  associatedSphereGreenCertificateOfGraphs s (associatedSphereGreenPairOfInput s input)
    (associatedSphereGreenSelectedGraphs s input) (associatedSphereGreenRangeTransfer s input)

/-- Complete the Green certificate over the specified common native models and kernel data. -/
theorem nonempty_associatedSphereGreenCertificate (input : AssociatedSphereGreenCoreInput s) :
    Nonempty (AssociatedSphereGreenCertificate s) :=
  ⟨associatedSphereGreenCertificateOfInput s input⟩

end GreenProduction

end AtiyahSinger
