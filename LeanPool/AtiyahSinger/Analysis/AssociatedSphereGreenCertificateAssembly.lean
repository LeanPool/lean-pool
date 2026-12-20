/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenSelection

/-!
# Assembly of the Green graph certificate

For a fixed signed Green pair, transfer the joint-graph consequence to the
closed-range, finite-kernel and coefficient-index certificate.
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
local instance greenCertificateAssemblySphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenCertificateAssemblySphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenCertificateAssemblyBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenCertificateAssemblyBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenCertificateAssemblySphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenCertificateAssemblySphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenCertificateAssemblyBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenCertificateAssemblyBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenCertificateAssemblySphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenCertificateAssemblySphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenCertificateAssemblyBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenCertificateAssemblyBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenCertificateAssemblySphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenCertificateAssemblySphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenCertificateAssemblySourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenCertificateAssemblyTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenCertificateAssemblySourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenCertificateAssemblyTargetTargetCornerTopology :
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


/-- The original signed graph and crossing predicates with a specified consequence. -/
def AssociatedSphereGreenGraphsWith (pair : AssociatedSphereGreenPair s)
    (finish : Prop) : Prop :=
  sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₀₀.rank)) pair.native₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₁₀.rank)) pair.native₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₀₁.rank)) pair.native₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₁₁.rank)) pair.native₁₁.Fiber
    HasNativeGradedGreenGraphs pair.inclusion₀₀ pair.inclusion₁₀ pair.inclusion₀₁ pair.inclusion₁₁
      H₀ H₁ pair.vertical₀ pair.vertical₁ pair.horizontalAdjoint₀ pair.horizontalAdjoint₁
      pair.verticalAdjoint₀ pair.verticalAdjoint₁ pair.graded pair.gradedAdjoint finish]

/-- The closed-range, finite-kernel and coefficient-index data of the fixed pair. -/
def AssociatedSphereGreenRangeData (pair : AssociatedSphereGreenPair s) : Prop :=
  sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₀₀.rank)) pair.native₀₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₁₀.rank)) pair.native₁₀.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₀₁.rank)) pair.native₀₁.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin pair.native₁₁.rank)) pair.native₁₁.Fiber
    HasNativeGradedGreenRangeData pair.graded pair.gradedAdjoint
      (AssociatedSphereGreenIndexFormula s
        ((Module.finrank ℂ pair.graded.ker : ℤ) - Module.finrank ℂ pair.gradedAdjoint.ker))]

/-- Assemble a Green certificate by transferring the prescribed graph consequence. -/
def associatedSphereGreenCertificateOfGraphs (pair : AssociatedSphereGreenPair s)
    {before : Prop} (graphs : AssociatedSphereGreenGraphsWith s pair before)
    (transfer : before → AssociatedSphereGreenRangeData s pair) :
    AssociatedSphereGreenCertificate s := by
  delta AssociatedSphereGreenGraphsWith at graphs
  delta AssociatedSphereGreenRangeData at transfer
  have complete := HasNativeGradedGreenGraphs.mono graphs transfer
  exact {
    toAssociatedSphereGreenPair := pair
    graded_spec := by
      delta HasAssociatedSphereGreenCertificate HasNativeGradedGreenSpec
      exact complete }

end GreenProduction

end AtiyahSinger
