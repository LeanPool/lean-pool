/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenCoreWitness

/-!
# The complete dependent Green witness data

Select each native model, local adjoint and graded operator once. The named
field types retain the original existence certificates while permitting proof
comparisons on abstract selected data.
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
local notation "E" => s.baseSource
local notation "E'" => s.baseTarget
local notation "F" => s.fiberSource
local notation "F'" => s.fiberTarget
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "h" => s.baseSourceMetric
local notation "h'" => s.baseTargetMetric
local notation "k" => s.fiberSourceMetric
local notation "k'" => s.fiberTargetMetric
local notation "ν" => s.fiberMeasure
local notation "C" => s.localization
local notation "Q" => s.fiberOperator
local notation "hσ" => s.fiberAction_smooth
local notation "hσ'" => s.fiberTargetAction_smooth
local notation "hQ" => s.fiberOperator_equivariant
local notation "hQell" => s.fiberOperator_elliptic

local notation "A" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberSource.rank) s.fiberSource.Fiber
local notation "A'" =>
  nativeSmoothComplexBundleAtlas (n := r) (r := s.fiberTarget.rank) s.fiberTarget.Fiber
local notation "hA" => s.fiberAction.isSmoothAtlas_native IG hσ
local notation "hA'" => s.fiberTargetAction.isSmoothAtlas_native IG hσ'
local notation "QA" => s.fiberOperator.toAtlasPseudodifferentialOperator
local notation "JA" => PseudodifferentialOperator.toAtlasPseudodifferentialOperator
    (s.fiberOperator.metricFormalAdjoint k k')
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

/-! The local instances are the same canonical models used in the original core call. -/
/-- The original smooth positive sphere measure. -/
local instance greenCoreSelectionSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenCoreSelectionSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenCoreSelectionBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenCoreSelectionBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenCoreSelectionSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenCoreSelectionSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenCoreSelectionBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenCoreSelectionBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenCoreSelectionSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenCoreSelectionSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenCoreSelectionBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenCoreSelectionBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenCoreSelectionSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenCoreSelectionSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenCoreSelectionSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenCoreSelectionTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenCoreSelectionSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenCoreSelectionTargetTargetCornerTopology :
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


/-- The original equivariance proofs and their common graded-kernel certificate. -/
structure AssociatedSphereGreenCoreCertificate where
  /-- Equivariance of the original forward fiber operator. -/
  operator_equivariant : (QA).IsEquivariant IG σ σ' hA hA'
  /-- Equivariance of the literal fiber adjoint. -/
  adjoint_equivariant : (JA).IsEquivariant IG σ' σ hA' hA
  /-- The common graded-kernel certificate. -/
  core : AssociatedSphereGreenCoreTail s operator_equivariant adjoint_equivariant

/-- The type of the four native metric models supplied by the common certificate. -/
def AssociatedSphereGreenSelectedModelsType
    (certificate : AssociatedSphereGreenCoreCertificate s) : Type _ :=
  type_of% (sphereContext%[associatedSphereChooseFourNativeModels certificate.core])

/-- Select the native metric models from the original common certificate. -/
def associatedSphereGreenSelectModels (certificate : AssociatedSphereGreenCoreCertificate s) :
    AssociatedSphereGreenSelectedModelsType s certificate :=
  sphereContext%[associatedSphereChooseFourNativeModels certificate.core]

section SelectedTypes

variable {certificate : AssociatedSphereGreenCoreCertificate s}

/-- The first local adjoint certificate over the four prescribed native models. -/
def AssociatedSphereGreenSelectedLocalAdjoint₀Type
    (models : AssociatedSphereGreenSelectedModelsType s certificate) : Type _ :=
  type_of% (associatedSphereChooseLocalAdjoint models.spec.2.2.2.2.2.2.2.2)

/-- Select the first local cutoff and its reverse pieces. -/
def associatedSphereGreenSelectLocalAdjoint₀
    (models : AssociatedSphereGreenSelectedModelsType s certificate) :
    AssociatedSphereGreenSelectedLocalAdjoint₀Type s models :=
  associatedSphereChooseLocalAdjoint models.spec.2.2.2.2.2.2.2.2

variable {models : AssociatedSphereGreenSelectedModelsType s certificate}

/-- The second local adjoint certificate over the first selected pieces. -/
def AssociatedSphereGreenSelectedLocalAdjoint₁Type
    (first : AssociatedSphereGreenSelectedLocalAdjoint₀Type s models) : Type _ :=
  type_of% (associatedSphereChooseLocalAdjoint first.hconclusion)

/-- Select the second local cutoff from the first certificate. -/
def associatedSphereGreenSelectLocalAdjoint₁
    (first : AssociatedSphereGreenSelectedLocalAdjoint₀Type s models) :
    AssociatedSphereGreenSelectedLocalAdjoint₁Type s first :=
  associatedSphereChooseLocalAdjoint first.hconclusion

variable {first : AssociatedSphereGreenSelectedLocalAdjoint₀Type s models}

/-- The horizontal adjoints selected from the common local certificate. -/
def AssociatedSphereGreenSelectedHorizontalType
    (second : AssociatedSphereGreenSelectedLocalAdjoint₁Type s first) : Type _ :=
  sphereContext%[type_of% (associatedSphereChooseDependentPair second.hconclusion)]

/-- Select the horizontal adjoints over the fixed local pieces. -/
def associatedSphereGreenSelectHorizontal
    (second : AssociatedSphereGreenSelectedLocalAdjoint₁Type s first) :
    AssociatedSphereGreenSelectedHorizontalType s second :=
  sphereContext%[associatedSphereChooseDependentPair second.hconclusion]

variable {second : AssociatedSphereGreenSelectedLocalAdjoint₁Type s first}

/-- The graded operator data selected from the horizontal adjoint certificate. -/
def AssociatedSphereGreenSelectedGradedType
    (horizontal : AssociatedSphereGreenSelectedHorizontalType s second) : Type _ :=
  type_of% (associatedSphereChooseDependentPair horizontal.spec.2.2.2.2.2.2)

/-- Select the two signed graded operators with their common graph certificate. -/
def associatedSphereGreenSelectGraded
    (horizontal : AssociatedSphereGreenSelectedHorizontalType s second) :
    AssociatedSphereGreenSelectedGradedType s horizontal :=
  associatedSphereChooseDependentPair horizontal.spec.2.2.2.2.2.2

end SelectedTypes

/-- The original certificate with its successive dependent witnesses selected once. -/
structure AssociatedSphereGreenCoreInput where
  /-- The common graded-kernel certificate with its equivariance proofs. -/
  certificate : AssociatedSphereGreenCoreCertificate s
  /-- The four selected native metric models and their common certificate. -/
  models : AssociatedSphereGreenSelectedModelsType s certificate
  /-- The first selected local cutoff and its reverse pieces. -/
  localAdjoint₀ : AssociatedSphereGreenSelectedLocalAdjoint₀Type s models
  /-- The second selected local cutoff and its reverse pieces. -/
  localAdjoint₁ : AssociatedSphereGreenSelectedLocalAdjoint₁Type s localAdjoint₀
  /-- The horizontal adjoint maps selected from the same certificate. -/
  horizontal : AssociatedSphereGreenSelectedHorizontalType s localAdjoint₁
  /-- The signed graded operators and their common graph certificate. -/
  graded : AssociatedSphereGreenSelectedGradedType s horizontal

/-- Select the dependent Green data from the original common kernel certificate. -/
def associatedSphereGreenCoreInputOfCore
    (forward : (QA).IsEquivariant IG σ σ' hA hA')
    (reverse : (JA).IsEquivariant IG σ' σ hA' hA)
    (core : AssociatedSphereGreenCoreTail s forward reverse) : AssociatedSphereGreenCoreInput s :=
  let certificate : AssociatedSphereGreenCoreCertificate s := ⟨forward, reverse, core⟩
  let models := associatedSphereGreenSelectModels s certificate
  let localAdjoint₀ := associatedSphereGreenSelectLocalAdjoint₀ s models
  let localAdjoint₁ := associatedSphereGreenSelectLocalAdjoint₁ s localAdjoint₀
  let horizontal := associatedSphereGreenSelectHorizontal s localAdjoint₁
  let graded := associatedSphereGreenSelectGraded s horizontal
  ⟨certificate, models, localAdjoint₀, localAdjoint₁, horizontal, graded⟩

/-- The four native metric models selected from the given kernel certificate. -/
def associatedSphereGreenModelsOfInput (input : AssociatedSphereGreenCoreInput s) := input.models

/-- Select the local cutoffs, exact reverse pieces and their remaining certificate. -/
def associatedSphereGreenLocalAdjoint₀OfInput (input : AssociatedSphereGreenCoreInput s) :=
  input.localAdjoint₀

/-- Select the local cutoffs, exact reverse pieces and their remaining certificate. -/
def associatedSphereGreenLocalAdjoint₁OfInput (input : AssociatedSphereGreenCoreInput s) :=
  input.localAdjoint₁

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₀₀OfInput (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let models := associatedSphereGreenModelsOfInput s input
    associatedSphereGreenFrame₀₀OfNative s models.metric₀₀ models.model₀₀
      models.spec.1 models.spec.2.2.2.2.1]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₁₀OfInput (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let models := associatedSphereGreenModelsOfInput s input
    associatedSphereGreenFrame₁₀OfNative s models.metric₁₀ models.model₁₀
      models.spec.2.1 models.spec.2.2.2.2.2.1]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₀₁OfInput (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let models := associatedSphereGreenModelsOfInput s input
    associatedSphereGreenFrame₀₁OfNative s models.metric₀₁ models.model₀₁
      models.spec.2.2.1 models.spec.2.2.2.2.2.2.1]

/-- The selected native model and its prescribed smooth atlas comparison. -/
def associatedSphereGreenFrame₁₁OfInput (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let models := associatedSphereGreenModelsOfInput s input
    associatedSphereGreenFrame₁₁OfNative s models.metric₁₁ models.model₁₁
      models.spec.2.2.2.1 models.spec.2.2.2.2.2.2.2.1]

end GreenProduction

end AtiyahSinger
