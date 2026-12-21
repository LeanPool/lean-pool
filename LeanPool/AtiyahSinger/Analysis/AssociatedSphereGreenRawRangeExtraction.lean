/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRawGraphs
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRangeTransfer

/-!
# Range extraction from the original joint graph certificate

The final range and index conclusion is independent of the four auxiliary
joint graph witnesses. Reduce that conclusion onto the prescribed models.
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

private theorem propOfFourJointWitnesses {First Second Third Fourth : Type*} {Conclusion : Prop}
    (witness : ∃ (_ : First) (_ : Second) (_ : Third) (_ : Fourth), Conclusion) : Conclusion := by
  obtain ⟨_, _, _, _, proof⟩ := witness
  exact proof

/-- Transfer the range data of the original four joint graphs. -/
theorem associatedSphereGreenRawRangeTransfer (input : AssociatedSphereGreenCoreInput s) :
    associatedSphereGreenJointTail s input → AssociatedSphereGreenRawRangeData s input := by
  intro joint
  delta associatedSphereGreenJointTail at joint
  delta HasAssociatedGradedKernelRangeIndexData associatedGradedKernelAtlasCallback at joint
  dsimp only [id] at joint
  have raw := propOfFourJointWitnesses joint
  delta AssociatedSphereGreenRawRangeData AssociatedSphereGreenRangeOnModels
    AssociatedSphereGreenIndexFormula associatedSphereGreenRawForward
    associatedSphereGreenRawReverse
    associatedSphereGreenGradedDataOfInput associatedSphereGreenGradedOperatorType
    associatedSphereGreenRawModel₀₀ associatedSphereGreenRawModel₁₀
    associatedSphereGreenRawModel₀₁ associatedSphereGreenRawModel₁₁
    associatedSphereGreenModelsOfInput
  change @HasNativeGradedGreenRangeData _ _ _ _ _ _ _ _ _
  convert raw using 1

end GreenProduction

end AtiyahSinger
