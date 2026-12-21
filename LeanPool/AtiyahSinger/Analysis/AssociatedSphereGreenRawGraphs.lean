/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenModelGraphs

/-!
# The original metric inclusions and graph comparisons

The native metric bundles and their inclusions are fixed before the graded
graph comparisons. Equalities of the chosen bundles and heterogeneous
equalities of the corresponding maps transport the original graph data.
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
local instance greenRawGraphSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenRawGraphSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenRawGraphBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenRawGraphBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenRawGraphSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenRawGraphSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenRawGraphBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenRawGraphBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenRawGraphSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenRawGraphSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenRawGraphBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenRawGraphBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenRawGraphSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenRawGraphSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenRawGraphSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenRawGraphTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenRawGraphSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenRawGraphTargetTargetCornerTopology :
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


/-- The metric inclusion associated to an atlas and its prescribed native comparison. -/
def associatedSphereGreenModelInclusion {Fiber : Z → Type*}
    [∀ z, AddCommGroup (Fiber z)] [∀ z, Module ℂ (Fiber z)]
    [TopologicalSpace (TotalSpace Unit Fiber)]
    (atlas : sphereContext%[SmoothComplexBundleAtlas (n := n + r) Fiber])
    (model : AssociatedSphereNativeMetricBundle s)
    (comparison : sphereContext%[SmoothAtlasNativeComparison atlas model.1]) :
    sphereContext%[AssociatedSphereGreenModelInclusionType s model atlas.smoothSections] := by
  delta AssociatedSphereGreenModelInclusionType
  exact sphereContext%[
    letI := modelTopology (EuclideanSpace ℂ (Fin model.1.rank)) model.1.Fiber
    (model.2.smoothToL2 η).comp
      (SmoothAtlasNativeComparison.sectionEquiv atlas model.1 comparison).toLinearMap]

/-- Equality of the prescribed native models and comparisons identifies their inclusions. -/
theorem associatedSphereGreenModelInclusion_heq {Fiber : Z → Type*}
    [∀ z, AddCommGroup (Fiber z)] [∀ z, Module ℂ (Fiber z)]
    [TopologicalSpace (TotalSpace Unit Fiber)]
    (atlas : sphereContext%[SmoothComplexBundleAtlas (n := n + r) Fiber])
    {model next : AssociatedSphereNativeMetricBundle s} (modelEq : model = next)
    (comparison : sphereContext%[SmoothAtlasNativeComparison atlas model.1])
    (nextComparison : sphereContext%[SmoothAtlasNativeComparison atlas next.1])
    (comparisonEq : HEq comparison nextComparison) :
    HEq (associatedSphereGreenModelInclusion s atlas model comparison)
      (associatedSphereGreenModelInclusion s atlas next nextComparison) := by
  subst next
  have comparisonEq' := eq_of_heq comparisonEq
  subst nextComparison
  rfl

/-- The original metric inclusion at corner ₀₀. -/
def associatedSphereGreenRawInclusion₀₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[AssociatedSphereGreenModelInclusionType s
      (associatedSphereGreenRawModel₀₀ s input) (A₀₀).smoothSections] :=
  sphereContext%[associatedSphereGreenModelInclusion s A₀₀
    (associatedSphereGreenRawModel₀₀ s input) input.models.model₀₀.comparison]

/-- The original metric inclusion at corner ₁₀. -/
def associatedSphereGreenRawInclusion₁₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[AssociatedSphereGreenModelInclusionType s
      (associatedSphereGreenRawModel₁₀ s input) (A₁₀).smoothSections] :=
  sphereContext%[associatedSphereGreenModelInclusion s A₁₀
    (associatedSphereGreenRawModel₁₀ s input) input.models.model₁₀.comparison]

/-- The original metric inclusion at corner ₀₁. -/
def associatedSphereGreenRawInclusion₀₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[AssociatedSphereGreenModelInclusionType s
      (associatedSphereGreenRawModel₀₁ s input) (A₀₁).smoothSections] :=
  sphereContext%[associatedSphereGreenModelInclusion s A₀₁
    (associatedSphereGreenRawModel₀₁ s input) input.models.model₀₁.comparison]

/-- The original metric inclusion at corner ₁₁. -/
def associatedSphereGreenRawInclusion₁₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[AssociatedSphereGreenModelInclusionType s
      (associatedSphereGreenRawModel₁₁ s input) (A₁₁).smoothSections] :=
  sphereContext%[associatedSphereGreenModelInclusion s A₁₁
    (associatedSphereGreenRawModel₁₁ s input) input.models.model₁₁.comparison]

/-- The metric inclusions and signed operators chosen from the original witness. -/
def associatedSphereGreenRawModelMaps (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[AssociatedSphereGreenModelMaps s
      (associatedSphereGreenRawModel₀₀ s input) (associatedSphereGreenRawModel₁₁ s input)
      (associatedSphereGreenRawModel₁₀ s input) (associatedSphereGreenRawModel₀₁ s input)
      (A₀₀).smoothSections (A₁₀).smoothSections (A₀₁).smoothSections (A₁₁).smoothSections] :=
  sphereContext%[⟨associatedSphereGreenRawInclusion₀₀ s input,
    associatedSphereGreenRawInclusion₁₀ s input, associatedSphereGreenRawInclusion₀₁ s input,
    associatedSphereGreenRawInclusion₁₁ s input, associatedSphereGreenRawForward s input,
    associatedSphereGreenRawReverse s input⟩]

/-- The common conclusion of the original joint graphs. -/
def associatedSphereGreenJointTail (input : AssociatedSphereGreenCoreInput s) : Prop :=
  type_of% input.graded.spec.2.2.2.2.2.2.2

/-- The original vertical operator at corner ₀. -/
def associatedSphereGreenRawVertical₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₀₀).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
    S s.baseSource.Fiber A σ hA A' σ' hA' QA input.certificate.operator_equivariant]

/-- The original literal vertical adjoint at corner ₀. -/
def associatedSphereGreenRawVerticalAdjoint₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₀₁).smoothSections →ₗ[ℂ] (A₀₀).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseSource.rank)
    S s.baseSource.Fiber A' σ' hA' A σ hA JA input.certificate.adjoint_equivariant]

/-- The selected original horizontal adjoint at corner ₀. -/
def associatedSphereGreenRawHorizontalAdjoint₀ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₀₀).smoothSections] :=
  associatedSphereGreenHorizontalSelectedMap₀OfInput s input

/-- The original vertical operator at corner ₁. -/
def associatedSphereGreenRawVertical₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₁₀).smoothSections →ₗ[ℂ] (A₁₁).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
    S s.baseTarget.Fiber A σ hA A' σ' hA' QA input.certificate.operator_equivariant]

/-- The original literal vertical adjoint at corner ₁. -/
def associatedSphereGreenRawVerticalAdjoint₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₁₀).smoothSections] :=
  sphereContext%[associatedSphereTensorVerticalOperator (a := s.baseTarget.rank)
    S s.baseTarget.Fiber A' σ' hA' A σ hA JA input.certificate.adjoint_equivariant]

/-- The selected original horizontal adjoint at corner ₁. -/
def associatedSphereGreenRawHorizontalAdjoint₁ (input : AssociatedSphereGreenCoreInput s) :
    sphereContext%[(A₁₁).smoothSections →ₗ[ℂ] (A₀₁).smoothSections] :=
  associatedSphereGreenHorizontalSelectedMap₁OfInput s input

/-- The graph property with the original metric and smooth maps made explicit. -/
def AssociatedSphereGreenRawModelGraphData (input : AssociatedSphereGreenCoreInput s) : Prop :=
  sphereContext%[
    AssociatedSphereGreenModelGraphs s (associatedSphereGreenRawModelMaps s input)
      H₀ H₁ (associatedSphereGreenRawVertical₀ s input) (associatedSphereGreenRawVertical₁ s input)
      (associatedSphereGreenRawHorizontalAdjoint₀ s input)
      (associatedSphereGreenRawHorizontalAdjoint₁ s input)
      (associatedSphereGreenRawVerticalAdjoint₀ s input)
      (associatedSphereGreenRawVerticalAdjoint₁ s input) (associatedSphereGreenJointTail s input)]

/-- The original witness has the prescribed graph comparisons. -/
theorem associatedSphereGreenRawGraphs (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenRawModelGraphData s input := by
  delta AssociatedSphereGreenRawModelGraphData AssociatedSphereGreenModelGraphs
    associatedSphereGreenRawModelMaps AssociatedSphereGreenModelInclusionType
    associatedSphereGreenRawInclusion₀₀ associatedSphereGreenRawInclusion₁₀
    associatedSphereGreenRawInclusion₀₁ associatedSphereGreenRawInclusion₁₁
    associatedSphereGreenModelInclusion
    associatedSphereGreenRawForward associatedSphereGreenRawReverse
    associatedSphereGreenGradedDataOfInput associatedSphereGreenJointTail
    associatedSphereGreenRawVertical₀ associatedSphereGreenRawVertical₁
    associatedSphereGreenRawVerticalAdjoint₀ associatedSphereGreenRawVerticalAdjoint₁
    associatedSphereGreenRawHorizontalAdjoint₀ associatedSphereGreenRawHorizontalAdjoint₁
    associatedSphereGreenHorizontalSelectedMap₀OfInput
    associatedSphereGreenHorizontalSelectedMap₁OfInput associatedSphereGreenHorizontalDataOfInput
  exact input.graded.spec

end GreenProduction

end AtiyahSinger
