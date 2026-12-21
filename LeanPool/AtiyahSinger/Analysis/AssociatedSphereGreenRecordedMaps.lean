/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenRawGraphs

/-!
# Prescribed metric inclusions of the recorded Green pair

Each recorded native comparison is the one chosen by the original kernel
witness. Transport the inclusions separately before comparing the signed graphs.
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
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint s.fiberSourceMetric s.fiberTargetMetric)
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
local instance greenRecordedMapSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenRecordedMapSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenRecordedMapBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenRecordedMapBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenRecordedMapSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenRecordedMapSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenRecordedMapBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenRecordedMapBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenRecordedMapSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenRecordedMapSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenRecordedMapBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenRecordedMapBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenRecordedMapSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenRecordedMapSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenRecordedMapSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenRecordedMapTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenRecordedMapSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenRecordedMapTargetTargetCornerTopology :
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


/-- The prescribed atlas comparison of the recorded corner ₀₀. -/
def associatedSphereGreenRecordedComparison₀₀ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[SmoothAtlasNativeComparison A₀₀
      (associatedSphereGreenAdjointsModel₀₀ s pair.toAssociatedSphereGreenAdjoints).1] :=
  sphereContext%[⟨pair.nativeIso₀₀, pair.nativeIso₀₀_smooth, pair.nativeIso₀₀_symm_smooth⟩]

/-- The recorded inclusion at corner ₀₀ uses its prescribed atlas comparison. -/
theorem associatedSphereGreenRecordedInclusion₀₀ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[HEq
      (associatedSphereGreenModelInclusion s A₀₀
        (associatedSphereGreenAdjointsModel₀₀ s pair.toAssociatedSphereGreenAdjoints)
        (associatedSphereGreenRecordedComparison₀₀ s pair))
      (associatedSphereGreenPairModelMaps s pair).inclusion₀₀] := by
  delta associatedSphereGreenModelInclusion associatedSphereGreenRecordedComparison₀₀
    associatedSphereGreenPairModelMaps AssociatedSphereGreenPair.inclusion₀₀
    AssociatedSphereGreenPair.sectionEquiv₀₀ associatedSphereGreenAdjointsModel₀₀
  rfl

/-- The comparison supplied by the original native model at corner ₀₀. -/
def associatedSphereGreenRawComparison₀₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[SmoothAtlasNativeComparison A₀₀
      (associatedSphereGreenRawModel₀₀ s input).1] :=
  sphereContext%[input.models.model₀₀.comparison]

/-- The recorded comparison at corner ₀₀ is the original chosen one. -/
theorem associatedSphereGreenRecordedComparisonEq₀₀ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawComparison₀₀ s input)
      (associatedSphereGreenRecordedComparison₀₀ s (associatedSphereGreenPairOfInput s input)) := by
  delta associatedSphereGreenRawComparison₀₀ associatedSphereGreenRecordedComparison₀₀
  rfl

/-- The inclusion at corner ₀₀ is preserved by recording the selected models. -/
theorem associatedSphereGreenRecordedInclusionEq₀₀ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawInclusion₀₀ s input)
      (associatedSphereGreenPairModelMaps s
        (associatedSphereGreenPairOfInput s input)).inclusion₀₀ := by
  have comparison := sphereContext%[associatedSphereGreenModelInclusion_heq s A₀₀
    (associatedSphereGreenModelEq₀₀ s input)
    (associatedSphereGreenRawComparison₀₀ s input)
    (associatedSphereGreenRecordedComparison₀₀ s (associatedSphereGreenPairOfInput s input))
    (associatedSphereGreenRecordedComparisonEq₀₀ s input)]
  exact comparison.trans (associatedSphereGreenRecordedInclusion₀₀ s
    (associatedSphereGreenPairOfInput s input))

/-- The prescribed atlas comparison of the recorded corner ₁₀. -/
def associatedSphereGreenRecordedComparison₁₀ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[SmoothAtlasNativeComparison A₁₀
      (associatedSphereGreenAdjointsModel₁₀ s pair.toAssociatedSphereGreenAdjoints).1] :=
  sphereContext%[⟨pair.nativeIso₁₀, pair.nativeIso₁₀_smooth, pair.nativeIso₁₀_symm_smooth⟩]

/-- The recorded inclusion at corner ₁₀ uses its prescribed atlas comparison. -/
theorem associatedSphereGreenRecordedInclusion₁₀ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[HEq
      (associatedSphereGreenModelInclusion s A₁₀
        (associatedSphereGreenAdjointsModel₁₀ s pair.toAssociatedSphereGreenAdjoints)
        (associatedSphereGreenRecordedComparison₁₀ s pair))
      (associatedSphereGreenPairModelMaps s pair).inclusion₁₀] := by
  delta associatedSphereGreenModelInclusion associatedSphereGreenRecordedComparison₁₀
    associatedSphereGreenPairModelMaps AssociatedSphereGreenPair.inclusion₁₀
    AssociatedSphereGreenPair.sectionEquiv₁₀ associatedSphereGreenAdjointsModel₁₀
  rfl

/-- The comparison supplied by the original native model at corner ₁₀. -/
def associatedSphereGreenRawComparison₁₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[SmoothAtlasNativeComparison A₁₀
      (associatedSphereGreenRawModel₁₀ s input).1] :=
  sphereContext%[input.models.model₁₀.comparison]

/-- The recorded comparison at corner ₁₀ is the original chosen one. -/
theorem associatedSphereGreenRecordedComparisonEq₁₀ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawComparison₁₀ s input)
      (associatedSphereGreenRecordedComparison₁₀ s (associatedSphereGreenPairOfInput s input)) := by
  delta associatedSphereGreenRawComparison₁₀ associatedSphereGreenRecordedComparison₁₀
  rfl

/-- The inclusion at corner ₁₀ is preserved by recording the selected models. -/
theorem associatedSphereGreenRecordedInclusionEq₁₀ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawInclusion₁₀ s input)
      (associatedSphereGreenPairModelMaps s
        (associatedSphereGreenPairOfInput s input)).inclusion₁₀ := by
  have comparison := sphereContext%[associatedSphereGreenModelInclusion_heq s A₁₀
    (associatedSphereGreenModelEq₁₀ s input)
    (associatedSphereGreenRawComparison₁₀ s input)
    (associatedSphereGreenRecordedComparison₁₀ s (associatedSphereGreenPairOfInput s input))
    (associatedSphereGreenRecordedComparisonEq₁₀ s input)]
  exact comparison.trans (associatedSphereGreenRecordedInclusion₁₀ s
    (associatedSphereGreenPairOfInput s input))

/-- The prescribed atlas comparison of the recorded corner ₀₁. -/
def associatedSphereGreenRecordedComparison₀₁ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[SmoothAtlasNativeComparison A₀₁
      (associatedSphereGreenAdjointsModel₀₁ s pair.toAssociatedSphereGreenAdjoints).1] :=
  sphereContext%[⟨pair.nativeIso₀₁, pair.nativeIso₀₁_smooth, pair.nativeIso₀₁_symm_smooth⟩]

/-- The recorded inclusion at corner ₀₁ uses its prescribed atlas comparison. -/
theorem associatedSphereGreenRecordedInclusion₀₁ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[HEq
      (associatedSphereGreenModelInclusion s A₀₁
        (associatedSphereGreenAdjointsModel₀₁ s pair.toAssociatedSphereGreenAdjoints)
        (associatedSphereGreenRecordedComparison₀₁ s pair))
      (associatedSphereGreenPairModelMaps s pair).inclusion₀₁] := by
  delta associatedSphereGreenModelInclusion associatedSphereGreenRecordedComparison₀₁
    associatedSphereGreenPairModelMaps AssociatedSphereGreenPair.inclusion₀₁
    AssociatedSphereGreenPair.sectionEquiv₀₁ associatedSphereGreenAdjointsModel₀₁
  rfl

/-- The comparison supplied by the original native model at corner ₀₁. -/
def associatedSphereGreenRawComparison₀₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[SmoothAtlasNativeComparison A₀₁
      (associatedSphereGreenRawModel₀₁ s input).1] :=
  sphereContext%[input.models.model₀₁.comparison]

/-- The recorded comparison at corner ₀₁ is the original chosen one. -/
theorem associatedSphereGreenRecordedComparisonEq₀₁ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawComparison₀₁ s input)
      (associatedSphereGreenRecordedComparison₀₁ s (associatedSphereGreenPairOfInput s input)) := by
  delta associatedSphereGreenRawComparison₀₁ associatedSphereGreenRecordedComparison₀₁
  rfl

/-- The inclusion at corner ₀₁ is preserved by recording the selected models. -/
theorem associatedSphereGreenRecordedInclusionEq₀₁ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawInclusion₀₁ s input)
      (associatedSphereGreenPairModelMaps s
        (associatedSphereGreenPairOfInput s input)).inclusion₀₁ := by
  have comparison := sphereContext%[associatedSphereGreenModelInclusion_heq s A₀₁
    (associatedSphereGreenModelEq₀₁ s input)
    (associatedSphereGreenRawComparison₀₁ s input)
    (associatedSphereGreenRecordedComparison₀₁ s (associatedSphereGreenPairOfInput s input))
    (associatedSphereGreenRecordedComparisonEq₀₁ s input)]
  exact comparison.trans (associatedSphereGreenRecordedInclusion₀₁ s
    (associatedSphereGreenPairOfInput s input))

/-- The prescribed atlas comparison of the recorded corner ₁₁. -/
def associatedSphereGreenRecordedComparison₁₁ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[SmoothAtlasNativeComparison A₁₁
      (associatedSphereGreenAdjointsModel₁₁ s pair.toAssociatedSphereGreenAdjoints).1] :=
  sphereContext%[⟨pair.nativeIso₁₁, pair.nativeIso₁₁_smooth, pair.nativeIso₁₁_symm_smooth⟩]

/-- The recorded inclusion at corner ₁₁ uses its prescribed atlas comparison. -/
theorem associatedSphereGreenRecordedInclusion₁₁ (pair : AssociatedSphereGreenPair s) :
    sphereContext%[HEq
      (associatedSphereGreenModelInclusion s A₁₁
        (associatedSphereGreenAdjointsModel₁₁ s pair.toAssociatedSphereGreenAdjoints)
        (associatedSphereGreenRecordedComparison₁₁ s pair))
      (associatedSphereGreenPairModelMaps s pair).inclusion₁₁] := by
  delta associatedSphereGreenModelInclusion associatedSphereGreenRecordedComparison₁₁
    associatedSphereGreenPairModelMaps AssociatedSphereGreenPair.inclusion₁₁
    AssociatedSphereGreenPair.sectionEquiv₁₁ associatedSphereGreenAdjointsModel₁₁
  rfl

/-- The comparison supplied by the original native model at corner ₁₁. -/
def associatedSphereGreenRawComparison₁₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[SmoothAtlasNativeComparison A₁₁
      (associatedSphereGreenRawModel₁₁ s input).1] :=
  sphereContext%[input.models.model₁₁.comparison]

/-- The recorded comparison at corner ₁₁ is the original chosen one. -/
theorem associatedSphereGreenRecordedComparisonEq₁₁ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawComparison₁₁ s input)
      (associatedSphereGreenRecordedComparison₁₁ s (associatedSphereGreenPairOfInput s input)) := by
  delta associatedSphereGreenRawComparison₁₁ associatedSphereGreenRecordedComparison₁₁
  rfl

/-- The inclusion at corner ₁₁ is preserved by recording the selected models. -/
theorem associatedSphereGreenRecordedInclusionEq₁₁ (input : AssociatedSphereGreenCoreInput s) :
    HEq (associatedSphereGreenRawInclusion₁₁ s input)
      (associatedSphereGreenPairModelMaps s
        (associatedSphereGreenPairOfInput s input)).inclusion₁₁ := by
  have comparison := sphereContext%[associatedSphereGreenModelInclusion_heq s A₁₁
    (associatedSphereGreenModelEq₁₁ s input)
    (associatedSphereGreenRawComparison₁₁ s input)
    (associatedSphereGreenRecordedComparison₁₁ s (associatedSphereGreenPairOfInput s input))
    (associatedSphereGreenRecordedComparisonEq₁₁ s input)]
  exact comparison.trans (associatedSphereGreenRecordedInclusion₁₁ s
    (associatedSphereGreenPairOfInput s input))

end GreenProduction

end AtiyahSinger
