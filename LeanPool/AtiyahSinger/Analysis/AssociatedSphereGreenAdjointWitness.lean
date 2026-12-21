/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereGreenCoreSelection

/-!
# Green adjoint certificates

Construct the two exact horizontal adjoints on the fixed native models and
retain the full vertical adjunctions from their common graded-kernel certificate.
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
local instance greenAdjointWitnessSphereMeasureSmooth : IsSmoothPositiveMeasure (n := r) ν :=
  s.fiberMeasure_smooth
/-- Finiteness of the original sphere measure. -/
local instance greenAdjointWitnessSphereMeasureFinite : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν
/-- The canonical model topology of the selected base source bundle. -/
local instance associatedSphereGreenAdjointWitnessBaseSourceTopology :
    TopologicalSpace (TotalSpace Unit s.baseSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- The canonical model topology of the selected base target bundle. -/
local instance associatedSphereGreenAdjointWitnessBaseTargetTopology :
    TopologicalSpace (TotalSpace Unit s.baseTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- The canonical model topology of the selected sphere source bundle. -/
local instance associatedSphereGreenAdjointWitnessSphereSourceTopology :
    TopologicalSpace (TotalSpace Unit s.fiberSource.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- The canonical model topology of the selected sphere target bundle. -/
local instance associatedSphereGreenAdjointWitnessSphereTargetTopology :
    TopologicalSpace (TotalSpace Unit s.fiberTarget.Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite rank of the source bundle over the base. -/
local instance greenAdjointWitnessBaseSourceFiniteRank : IsFiniteRank s.baseSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber
/-- Finite rank of the target bundle over the base. -/
local instance greenAdjointWitnessBaseTargetFiniteRank : IsFiniteRank s.baseTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber
/-- Finite rank of the source bundle over the sphere. -/
local instance greenAdjointWitnessSphereSourceFiniteRank : IsFiniteRank s.fiberSource.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber
/-- Finite rank of the target bundle over the sphere. -/
local instance greenAdjointWitnessSphereTargetFiniteRank : IsFiniteRank s.fiberTarget.Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber
/-- Finite-dimensional source fibers over the base. -/
local instance greenAdjointWitnessBaseSourceFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseSource.rank)) s.baseSource.Fiber x
/-- Finite-dimensional target fibers over the base. -/
local instance greenAdjointWitnessBaseTargetFiniteDimensional
    (x : B) : FiniteDimensional ℂ (s.baseTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.baseTarget.rank)) s.baseTarget.Fiber x
/-- Finite-dimensional source fibers over the sphere. -/
local instance greenAdjointWitnessSphereSourceFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberSource.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberSource.rank)) s.fiberSource.Fiber x
/-- Finite-dimensional target fibers over the sphere. -/
local instance greenAdjointWitnessSphereTargetFiniteDimensional
    (x : Y) : FiniteDimensional ℂ (s.fiberTarget.Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin s.fiberTarget.rank)) s.fiberTarget.Fiber x
/-- The tensor bundle topology of the base source and sphere source corner. -/
local instance associatedSphereGreenAdjointWitnessSourceSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D
/-- The tensor bundle topology of the base target and sphere source corner. -/
local instance associatedSphereGreenAdjointWitnessTargetSourceCornerTopology :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS s.baseTarget.Fiber D
/-- The tensor bundle topology of the base source and sphere target corner. -/
local instance associatedSphereGreenAdjointWitnessSourceTargetCornerTopology :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS s.baseSource.Fiber D'
/-- The tensor bundle topology of the base target and sphere target corner. -/
local instance associatedSphereGreenAdjointWitnessTargetTargetCornerTopology :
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


/-- The two selected horizontal adjoints and their common kernel certificate. -/
def associatedSphereGreenHorizontalDataOfInput (input : AssociatedSphereGreenCoreInput s) :=
  input.horizontal

/-- The two signed graded operators selected from the common certificate. -/
def associatedSphereGreenGradedDataOfInput (input : AssociatedSphereGreenCoreInput s) :=
  input.graded

/-- The two fixed native frames determining this horizontal adjoint. -/
def associatedSphereGreenHorizontalFrames₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereHorizontalAdjoint₀OfFrames s
    (associatedSphereGreenFrame₀₀OfInput s input)
    (associatedSphereGreenFrame₁₀OfInput s input)]

/-- The smooth supported local cutoffs of the selected horizontal adjoint. -/
def associatedSphereGreenHorizontalSupport₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₀OfInput s input
    associatedSphereGreenHorizontalFrames₀OfInput s input
      localData.cutoff localData.hsmooth localData.hsupport]

/-- The local adjoint pieces retaining their prescribed plateau condition. -/
def associatedSphereGreenHorizontalCutoff₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₀OfInput s input
    associatedSphereGreenHorizontalSupport₀OfInput s input
      localData.hplateau localData.adjoints]

/-- The exact local-coordinate formula of the fixed horizontal adjoint pieces. -/
def AssociatedSphereGreenHorizontalLocalFormula₀Type
    (input : AssociatedSphereGreenCoreInput s) : Prop :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₀OfInput s input
    AssociatedSphereHorizontalPieceAdjoint₀Formula s localData.cutoff localData.hsmooth
      localData.hsupport localData.adjoints]

/-- The selected local adjoint pieces have the exact coordinate formula. -/
theorem associatedSphereGreenHorizontalLocalFormula₀ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenHorizontalLocalFormula₀Type s input := by
  delta AssociatedSphereGreenHorizontalLocalFormula₀Type
    AssociatedSphereHorizontalPieceAdjoint₀Formula
  exact (associatedSphereGreenLocalAdjoint₀OfInput s input).hcoordinates

/-- The selected local adjoint pieces with their exact coordinate formula. -/
def associatedSphereGreenHorizontalFormula₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalCutoff₀OfInput s input
    (associatedSphereGreenHorizontalLocalFormula₀ s input)]

/-- The full horizontal reverse map from the common graded certificate. -/
def associatedSphereGreenHorizontalSelectedMap₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  (associatedSphereGreenHorizontalDataOfInput s input).first

/-- The full selected horizontal reverse map is the sum of its exact local pieces. -/
theorem associatedSphereGreenHorizontalSelectedMapSum₀
    (input : AssociatedSphereGreenCoreInput s) :
    type_of% (associatedSphereGreenHorizontalDataOfInput s input).spec.1 :=
  (associatedSphereGreenHorizontalDataOfInput s input).spec.1

/-- The horizontal adjoint data with the full selected reverse map. -/
def associatedSphereGreenHorizontalMapValue₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalFormula₀OfInput s input
    (associatedSphereGreenHorizontalSelectedMap₀OfInput s input)]

/-- The horizontal adjoint data with the exact finite-sum identity. -/
def associatedSphereGreenHorizontalMap₀OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalMapValue₀OfInput s input
    (associatedSphereGreenHorizontalSelectedMapSum₀ s input)]

/-- The selected full horizontal reverse map has the original metric adjunction. -/
theorem associatedSphereGreenHorizontalSelectedPairing₀
    (input : AssociatedSphereGreenCoreInput s) :
    type_of% (associatedSphereGreenHorizontalDataOfInput s input).spec.2.2.1 :=
  (associatedSphereGreenHorizontalDataOfInput s input).spec.2.2.1

/-- The complete horizontal adjoint certificate over the two fixed native frames. -/
def associatedSphereGreenHorizontal₀OfInput (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereHorizontalAdjoint₀ s :=
  sphereContext%[by
    refine associatedSphereGreenHorizontalMap₀OfInput s input ?_
    exact associatedSphereGreenHorizontalSelectedPairing₀ s input]

/-- The two fixed native frames determining this horizontal adjoint. -/
def associatedSphereGreenHorizontalFrames₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereHorizontalAdjoint₁OfFrames s
    (associatedSphereGreenFrame₀₁OfInput s input)
    (associatedSphereGreenFrame₁₁OfInput s input)]

/-- The smooth supported local cutoffs of the selected horizontal adjoint. -/
def associatedSphereGreenHorizontalSupport₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₁OfInput s input
    associatedSphereGreenHorizontalFrames₁OfInput s input
      localData.cutoff localData.hsmooth localData.hsupport]

/-- The local adjoint pieces retaining their prescribed plateau condition. -/
def associatedSphereGreenHorizontalCutoff₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₁OfInput s input
    associatedSphereGreenHorizontalSupport₁OfInput s input
      localData.hplateau localData.adjoints]

/-- The exact local-coordinate formula of the fixed horizontal adjoint pieces. -/
def AssociatedSphereGreenHorizontalLocalFormula₁Type
    (input : AssociatedSphereGreenCoreInput s) : Prop :=
  sphereContext%[
    let localData := associatedSphereGreenLocalAdjoint₁OfInput s input
    AssociatedSphereHorizontalPieceAdjoint₁Formula s localData.cutoff localData.hsmooth
      localData.hsupport localData.adjoints]

/-- The selected local adjoint pieces have the exact coordinate formula. -/
theorem associatedSphereGreenHorizontalLocalFormula₁ (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenHorizontalLocalFormula₁Type s input := by
  delta AssociatedSphereGreenHorizontalLocalFormula₁Type
    AssociatedSphereHorizontalPieceAdjoint₁Formula
  exact (associatedSphereGreenLocalAdjoint₁OfInput s input).hcoordinates

/-- The selected local adjoint pieces with their exact coordinate formula. -/
def associatedSphereGreenHorizontalFormula₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalCutoff₁OfInput s input
    (associatedSphereGreenHorizontalLocalFormula₁ s input)]

/-- The full horizontal reverse map from the common graded certificate. -/
def associatedSphereGreenHorizontalSelectedMap₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  (associatedSphereGreenHorizontalDataOfInput s input).second

/-- The full selected horizontal reverse map is the sum of its exact local pieces. -/
theorem associatedSphereGreenHorizontalSelectedMapSum₁
    (input : AssociatedSphereGreenCoreInput s) :
    type_of% (associatedSphereGreenHorizontalDataOfInput s input).spec.2.1 :=
  (associatedSphereGreenHorizontalDataOfInput s input).spec.2.1

/-- The horizontal adjoint data with the full selected reverse map. -/
def associatedSphereGreenHorizontalMapValue₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalFormula₁OfInput s input
    (associatedSphereGreenHorizontalSelectedMap₁OfInput s input)]

/-- The horizontal adjoint data with the exact finite-sum identity. -/
def associatedSphereGreenHorizontalMap₁OfInput
    (input : AssociatedSphereGreenCoreInput s) :=
  sphereContext%[associatedSphereGreenHorizontalMapValue₁OfInput s input
    (associatedSphereGreenHorizontalSelectedMapSum₁ s input)]

/-- The selected full horizontal reverse map has the original metric adjunction. -/
theorem associatedSphereGreenHorizontalSelectedPairing₁
    (input : AssociatedSphereGreenCoreInput s) :
    type_of% (associatedSphereGreenHorizontalDataOfInput s input).spec.2.2.2.1 :=
  (associatedSphereGreenHorizontalDataOfInput s input).spec.2.2.2.1

/-- The complete horizontal adjoint certificate over the two fixed native frames. -/
def associatedSphereGreenHorizontal₁OfInput (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereHorizontalAdjoint₁ s :=
  sphereContext%[by
    refine associatedSphereGreenHorizontalMap₁OfInput s input ?_
    exact associatedSphereGreenHorizontalSelectedPairing₁ s input]

/-- The exact horizontal and vertical adjoint certificate on the fixed native models. -/
def associatedSphereGreenAdjointsOfInput (input : AssociatedSphereGreenCoreInput s) :
    AssociatedSphereGreenAdjoints s :=
  sphereContext%[by
    let horizontalData := associatedSphereGreenHorizontalDataOfInput s input
    refine AssociatedSphereGreenAdjoints.mk
      ⟨input.certificate.operator_equivariant, input.certificate.adjoint_equivariant⟩
      (associatedSphereGreenHorizontal₀OfInput s input)
      (associatedSphereGreenHorizontal₁OfInput s input) ?_ ?_
    · delta AssociatedSphereVerticalAdjoint₀Pairing
      dsimp only [associatedSphereGreenHorizontal₀OfInput,
        associatedSphereGreenHorizontal₁OfInput,
        associatedSphereGreenHorizontalMap₀OfInput, associatedSphereGreenHorizontalMap₁OfInput,
        associatedSphereGreenHorizontalMapValue₀OfInput,
        associatedSphereGreenHorizontalMapValue₁OfInput,
        associatedSphereGreenHorizontalSelectedMap₀OfInput,
        associatedSphereGreenHorizontalSelectedMap₁OfInput,
        associatedSphereGreenHorizontalFormula₀OfInput,
        associatedSphereGreenHorizontalFormula₁OfInput,
        associatedSphereGreenHorizontalCutoff₀OfInput,
        associatedSphereGreenHorizontalCutoff₁OfInput,
        associatedSphereGreenHorizontalSupport₀OfInput,
        associatedSphereGreenHorizontalSupport₁OfInput,
        associatedSphereGreenHorizontalFrames₀OfInput,
        associatedSphereGreenHorizontalFrames₁OfInput,
        associatedSphereHorizontalAdjoint₀OfFrames, associatedSphereHorizontalAdjoint₁OfFrames,
        associatedSphereGreenFrame₀₀OfInput, associatedSphereGreenFrame₀₁OfInput,
        associatedSphereGreenFrame₀₀OfNative, associatedSphereGreenFrame₀₁OfNative]
      exact horizontalData.spec.2.2.2.2.1
    · delta AssociatedSphereVerticalAdjoint₁Pairing
      dsimp only [associatedSphereGreenHorizontal₀OfInput,
        associatedSphereGreenHorizontal₁OfInput,
        associatedSphereGreenHorizontalMap₀OfInput, associatedSphereGreenHorizontalMap₁OfInput,
        associatedSphereGreenHorizontalMapValue₀OfInput,
        associatedSphereGreenHorizontalMapValue₁OfInput,
        associatedSphereGreenHorizontalSelectedMap₀OfInput,
        associatedSphereGreenHorizontalSelectedMap₁OfInput,
        associatedSphereGreenHorizontalFormula₀OfInput,
        associatedSphereGreenHorizontalFormula₁OfInput,
        associatedSphereGreenHorizontalCutoff₀OfInput,
        associatedSphereGreenHorizontalCutoff₁OfInput,
        associatedSphereGreenHorizontalSupport₀OfInput,
        associatedSphereGreenHorizontalSupport₁OfInput,
        associatedSphereGreenHorizontalFrames₀OfInput,
        associatedSphereGreenHorizontalFrames₁OfInput,
        associatedSphereHorizontalAdjoint₀OfFrames, associatedSphereHorizontalAdjoint₁OfFrames,
        associatedSphereGreenFrame₁₀OfInput, associatedSphereGreenFrame₁₁OfInput,
        associatedSphereGreenFrame₁₀OfNative, associatedSphereGreenFrame₁₁OfNative]
      exact horizontalData.spec.2.2.2.2.2.1]


end GreenProduction

end AtiyahSinger
