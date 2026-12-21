/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelRealizations
public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelData

/-!
# Selected native-corner data for the associated-sphere Green pair

Choose the four zero-order completions, the prescribed forward and adjoint
realizations, the reverse coordinates and graph bounds. These fixed choices
form the kernel witness once the paired limit proofs are supplied.
-/
@[expose] public noncomputable section


namespace AtiyahSinger

open Bundle ComplexBundle Filter MeasureTheory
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

local notation "E" => s.baseSource
local notation "E'" => s.baseTarget
local notation "F" => s.fiberSource
local notation "F'" => s.fiberTarget
local notation "σ" => s.fiberAction
local notation "σ'" => s.fiberTargetAction
local notation "ν" => s.fiberMeasure

/-! ## Canonical models for the native corner data -/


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


variable (g : AssociatedSphereGreenSelection s)


local notation "N₀₀" => g.native₀₀

local notation "N₁₀" => g.native₁₀

local notation "N₀₁" => g.native₀₁

local notation "N₁₁" => g.native₁₁


variable (sums : AssociatedSphereNativeSums s g)

/- The selected data are shared with the cutoff and equality files. -/
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus


section KernelWitnessTypes

-- These terms use the atlas and measure supplied by the current seed.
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

/-- The original smooth positive sphere measure. -/
local instance kernelWitnessSphereMeasureSmoothSelectedData : IsSmoothPositiveMeasure (n :=
  r) ν := s.fiberMeasure_smooth

/-- Finiteness of the original sphere measure. -/
local instance kernelWitnessSphereMeasureFiniteSelectedData : IsFiniteMeasure ν :=
  isFiniteMeasure_of_smoothPositiveMeasure (n := r) ν

/-- The canonical model topology on the base source bundle. -/
local instance associatedSphereKernelWitnessBaseSourceTopologySelectedData :
    TopologicalSpace (TotalSpace Unit (E).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- The canonical model topology on the base target bundle. -/
local instance associatedSphereKernelWitnessBaseTargetTopologySelectedData :
    TopologicalSpace (TotalSpace Unit (E').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- The canonical model topology on the sphere source bundle. -/
local instance associatedSphereKernelWitnessSphereSourceTopologySelectedData :
    TopologicalSpace (TotalSpace Unit (F).Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- The canonical model topology on the sphere target bundle. -/
local instance associatedSphereKernelWitnessSphereTargetTopologySelectedData :
    TopologicalSpace (TotalSpace Unit (F').Fiber) :=
  modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite rank of the source bundle over the base. -/
local instance kernelWitnessBaseSourceFiniteRankSelectedData : IsFiniteRank (E).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber

/-- Finite rank of the target bundle over the base. -/
local instance kernelWitnessBaseTargetFiniteRankSelectedData : IsFiniteRank (E').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber

/-- Finite rank of the source bundle over the sphere. -/
local instance kernelWitnessSphereSourceFiniteRankSelectedData : IsFiniteRank (F).Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber

/-- Finite rank of the target bundle over the sphere. -/
local instance kernelWitnessSphereTargetFiniteRankSelectedData : IsFiniteRank (F').Fiber :=
  isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber

/-- Finite-dimensional source fibers over the base. -/
local instance kernelWitnessBaseSourceFiniteDimensionalSelectedData
    (x : B) : FiniteDimensional ℂ ((E).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x

/-- Finite-dimensional target fibers over the base. -/
local instance kernelWitnessBaseTargetFiniteDimensionalSelectedData
    (x : B) : FiniteDimensional ℂ ((E').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x

/-- Finite-dimensional source fibers over the sphere. -/
local instance kernelWitnessSphereSourceFiniteDimensionalSelectedData
    (x : Y) : FiniteDimensional ℂ ((F).Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x

/-- Finite-dimensional target fibers over the sphere. -/
local instance kernelWitnessSphereTargetFiniteDimensionalSelectedData
    (x : Y) : FiniteDimensional ℂ ((F').Fiber x) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x

/-- The tensor topology on the base source and sphere source corner. -/
local instance associatedSphereKernelWitnessSourceSourceCornerTopologySelectedData :
    TopologicalSpace (TotalSpace Unit T) :=
  pullbackTensorTotalTopology πS (E).Fiber D

/-- The tensor topology on the base target and sphere source corner. -/
local instance associatedSphereKernelWitnessTargetSourceCornerTopologySelectedData :
    TopologicalSpace (TotalSpace Unit U) :=
  pullbackTensorTotalTopology πS (E').Fiber D

/-- The tensor topology on the base source and sphere target corner. -/
local instance associatedSphereKernelWitnessSourceTargetCornerTopologySelectedData :
    TopologicalSpace (TotalSpace Unit T') :=
  pullbackTensorTotalTopology πS (E).Fiber D'

/-- The tensor topology on the base target and sphere target corner. -/
local instance associatedSphereKernelWitnessTargetTargetCornerTopologySelectedData :
    TopologicalSpace (TotalSpace Unit U') :=
  pullbackTensorTotalTopology πS (E').Fiber D'

/-- The canonical model topology on the native source-source corner. -/
local instance associatedSphereKernelWitnessNativeSourceSourceTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber]

/-- The canonical model topology on the native target-source corner. -/
local instance associatedSphereKernelWitnessNativeTargetSourceTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₀).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber]

/-- The canonical model topology on the native source-target corner. -/
local instance associatedSphereKernelWitnessNativeSourceTargetTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₀₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber]

/-- The canonical model topology on the native target-target corner. -/
local instance associatedSphereKernelWitnessNativeTargetTargetTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (N₁₁).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber]

/-- Finite-dimensional pulled-back base source fibers. -/
local instance kernelWitnessPulledBackBaseSourceFiniteDimensionalSelectedData
    (z : Z) : FiniteDimensional ℂ ((E).Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)

/-- Finite-dimensional pulled-back base target fibers. -/
local instance kernelWitnessPulledBackBaseTargetFiniteDimensionalSelectedData
    (z : Z) : FiniteDimensional ℂ ((E').Fiber (πS z)) :=
  VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)

/-- Finite rank of the associated source bundle. -/
local instance kernelWitnessAssociatedSourceFiniteRankSelectedData : IsFiniteRank D :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ

/-- Finite rank of the associated target bundle. -/
local instance kernelWitnessAssociatedTargetFiniteRankSelectedData : IsFiniteRank D' :=
  isFiniteRank_associatedEquivariant S.toIsPrincipalBundle σ'

/-- Finite-dimensional associated source fibers. -/
local instance kernelWitnessAssociatedSourceFiniteDimensionalSelectedData
    (z : Z) : FiniteDimensional ℂ (D z) := finite_fiber («E» := D) z

/-- Finite-dimensional associated target fibers. -/
local instance kernelWitnessAssociatedTargetFiniteDimensionalSelectedData
    (z : Z) : FiniteDimensional ℂ (D' z) := finite_fiber («E» := D') z

/-- The canonical model topology on the native even bundle. -/
local instance associatedSphereKernelWitnessNativeEvenTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nplus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber]

/-- The canonical model topology on the native odd bundle. -/
local instance associatedSphereKernelWitnessNativeOddTopologySelectedData :
    sphereContext%[TopologicalSpace (TotalSpace Unit (Nminus).Fiber)] :=
  sphereContext%[modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber]

/-- Select the supplied witness together with its exact defining predicate. -/
def associatedSphereKernelSelectedChoiceData {Witness : Type*} {predicate : Witness → Prop}
    (witnesses : ∃ item, predicate item) : {item : Witness // predicate item} :=
  ⟨witnesses.choose, witnesses.choose_spec⟩

/-- The selected zero-order completion and smooth identity at corner ₀₀. -/
def associatedSphereKernelZeroData₀₀ :
    {completion : AssociatedSphereKernelZero₀₀Type s g //
      associatedSphereKernelZeroSmooth₀₀ s g completion} := by
  let raw := associatedSphereKernelSelectedChoiceData
    (exists_associatedSphereSobolevZeroComparison₀₀ s g)
  refine ⟨raw.val, ?_⟩
  delta associatedSphereKernelZeroSmooth₀₀
  exact raw.property

/-- The selected zero-order completion and smooth identity at corner ₁₀. -/
def associatedSphereKernelZeroData₁₀ :
    {completion : AssociatedSphereKernelZero₁₀Type s g //
      associatedSphereKernelZeroSmooth₁₀ s g completion} := by
  let raw := associatedSphereKernelSelectedChoiceData
    (exists_associatedSphereSobolevZeroComparison₁₀ s g)
  refine ⟨raw.val, ?_⟩
  delta associatedSphereKernelZeroSmooth₁₀
  exact raw.property

/-- The selected zero-order completion and smooth identity at corner ₀₁. -/
def associatedSphereKernelZeroData₀₁ :
    {completion : AssociatedSphereKernelZero₀₁Type s g //
      associatedSphereKernelZeroSmooth₀₁ s g completion} := by
  let raw := associatedSphereKernelSelectedChoiceData
    (exists_associatedSphereSobolevZeroComparison₀₁ s g)
  refine ⟨raw.val, ?_⟩
  delta associatedSphereKernelZeroSmooth₀₁
  exact raw.property

/-- The selected zero-order completion and smooth identity at corner ₁₁. -/
def associatedSphereKernelZeroData₁₁ :
    {completion : AssociatedSphereKernelZero₁₁Type s g //
      associatedSphereKernelZeroSmooth₁₁ s g completion} := by
  let raw := associatedSphereKernelSelectedChoiceData
    (exists_associatedSphereSobolevZeroComparison₁₁ s g)
  refine ⟨raw.val, ?_⟩
  delta associatedSphereKernelZeroSmooth₁₁
  exact raw.property

/-- The selected forward vertical realization and smooth identity in row ₀. -/
def associatedSphereKernelVerticalData₀ :
    {realization : AssociatedSphereKernelVertical₀Type s g //
      associatedSphereKernelVerticalSmooth₀ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelVertical₀ s g)

/-- The selected forward vertical realization and smooth identity in row ₁. -/
def associatedSphereKernelVerticalData₁ :
    {realization : AssociatedSphereKernelVertical₁Type s g //
      associatedSphereKernelVerticalSmooth₁ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelVertical₁ s g)

/-- The selected horizontal adjoint realization and smooth identity in row ₀. -/
def associatedSphereKernelHorizontalAdjointData₀ :
    {realization : AssociatedSphereKernelHorizontalAdjoint₀Type s g //
      associatedSphereKernelHorizontalAdjointSmooth₀ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelHorizontalAdjoint₀ s g)

/-- The selected horizontal adjoint realization and smooth identity in row ₁. -/
def associatedSphereKernelHorizontalAdjointData₁ :
    {realization : AssociatedSphereKernelHorizontalAdjoint₁Type s g //
      associatedSphereKernelHorizontalAdjointSmooth₁ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelHorizontalAdjoint₁ s g)

/-- The selected vertical adjoint realization and smooth identity in row ₀. -/
def associatedSphereKernelVerticalAdjointData₀ :
    {realization : AssociatedSphereKernelVerticalAdjoint₀Type s g //
      associatedSphereKernelVerticalAdjointSmooth₀ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelVerticalAdjoint₀ s g)

/-- The selected vertical adjoint realization and smooth identity in row ₁. -/
def associatedSphereKernelVerticalAdjointData₁ :
    {realization : AssociatedSphereKernelVerticalAdjoint₁Type s g //
      associatedSphereKernelVerticalAdjointSmooth₁ s g realization} :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelVerticalAdjoint₁ s g)

/-- The selected reverse first-order coordinate for the odd native sum. -/
def associatedSphereKernelOddCoordinate :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelPhiMinus s g sums)

/-- The selected reverse zero-order coordinate for the even native sum. -/
def associatedSphereKernelEvenCoordinate :
    {coordinate : AssociatedSphereKernelPsiPlusType s g sums //
      associatedSphereKernelPsiPlusSmooth s g sums coordinate} :=
  sphereContext%[by
    let source := associatedSphereKernelZeroData₀₀ s g
    let target := associatedSphereKernelZeroData₁₁ s g
    exact associatedSphereKernelSelectedChoiceData
      (exists_associatedSphereKernelPsiPlus s g sums source.val target.val
        source.property target.property)]

/-- The selected nonnegative reverse graph estimate at corner ₀₀. -/
def associatedSphereKernelReverseData₀₀ :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelReverseEstimate₀₀ s g)

/-- The selected nonnegative reverse graph estimate at corner ₁₀. -/
def associatedSphereKernelReverseData₁₀ :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelReverseEstimate₁₀ s g)

/-- The selected nonnegative reverse graph estimate at corner ₀₁. -/
def associatedSphereKernelReverseData₀₁ :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelReverseEstimate₀₁ s g)

/-- The selected nonnegative reverse graph estimate at corner ₁₁. -/
def associatedSphereKernelReverseData₁₁ :=
  associatedSphereKernelSelectedChoiceData (exists_associatedSphereKernelReverseEstimate₁₁ s g)

/-- The paired horizontal limit for the selected completions and adjoint in row ₀. -/
def associatedSphereKernelSelectedHorizontalCondition₀ : Prop :=
  associatedSphereKernelHorizontalPaired₀ s g
      (associatedSphereKernelZeroData₀₀ s g).val (associatedSphereKernelZeroData₁₀ s g).val
      (associatedSphereKernelHorizontalAdjointData₀ s g).val

/-- The paired horizontal limit for the selected completions and adjoint in row ₁. -/
def associatedSphereKernelSelectedHorizontalCondition₁ : Prop :=
  associatedSphereKernelHorizontalPaired₁ s g
      (associatedSphereKernelZeroData₀₁ s g).val (associatedSphereKernelZeroData₁₁ s g).val
      (associatedSphereKernelHorizontalAdjointData₁ s g).val

/-- The paired vertical limit for the selected completions and realizations in row ₀. -/
def associatedSphereKernelSelectedVerticalCondition₀ : Prop :=
  associatedSphereKernelVerticalPaired₀ s g
      (associatedSphereKernelZeroData₀₀ s g).val (associatedSphereKernelZeroData₀₁ s g).val
      (associatedSphereKernelVerticalData₀ s g).val
      (associatedSphereKernelVerticalAdjointData₀ s g).val

/-- The paired vertical limit for the selected completions and realizations in row ₁. -/
def associatedSphereKernelSelectedVerticalCondition₁ : Prop :=
  associatedSphereKernelVerticalPaired₁ s g
      (associatedSphereKernelZeroData₁₀ s g).val (associatedSphereKernelZeroData₁₁ s g).val
      (associatedSphereKernelVerticalData₁ s g).val
      (associatedSphereKernelVerticalAdjointData₁ s g).val

/-- Assemble the fixed corner data with the four supplied paired-limit proofs. -/
def associatedSphereKernelWitnessRecord
    (horizontal₀ : associatedSphereKernelSelectedHorizontalCondition₀ s g)
    (horizontal₁ : associatedSphereKernelSelectedHorizontalCondition₁ s g)
    (vertical₀ : associatedSphereKernelSelectedVerticalCondition₀ s g)
    (vertical₁ : associatedSphereKernelSelectedVerticalCondition₁ s g) :
    AssociatedSphereKernelWitness s g sums :=
  {
    sobolevZero₀₀ := (associatedSphereKernelZeroData₀₀ s g).val
    sobolevZero₀₀_smooth := (associatedSphereKernelZeroData₀₀ s g).property
    sobolevZero₁₀ := (associatedSphereKernelZeroData₁₀ s g).val
    sobolevZero₁₀_smooth := (associatedSphereKernelZeroData₁₀ s g).property
    sobolevZero₀₁ := (associatedSphereKernelZeroData₀₁ s g).val
    sobolevZero₀₁_smooth := (associatedSphereKernelZeroData₀₁ s g).property
    sobolevZero₁₁ := (associatedSphereKernelZeroData₁₁ s g).val
    sobolevZero₁₁_smooth := (associatedSphereKernelZeroData₁₁ s g).property
    phiMinus := (associatedSphereKernelOddCoordinate s g sums).val
    psiPlus := (associatedSphereKernelEvenCoordinate s g sums).val
    phiMinus_smooth := (associatedSphereKernelOddCoordinate s g sums).property
    psiPlus_smooth := (associatedSphereKernelEvenCoordinate s g sums).property
    verticalRealization₀ := (associatedSphereKernelVerticalData₀ s g).val
    verticalRealization₀_smooth := (associatedSphereKernelVerticalData₀ s g).property
    verticalRealization₁ := (associatedSphereKernelVerticalData₁ s g).val
    verticalRealization₁_smooth := (associatedSphereKernelVerticalData₁ s g).property
    horizontalAdjointRealization₀ := (associatedSphereKernelHorizontalAdjointData₀ s g).val
    horizontalAdjointRealization₀_smooth :=
      (associatedSphereKernelHorizontalAdjointData₀ s g).property
    horizontalAdjointRealization₁ := (associatedSphereKernelHorizontalAdjointData₁ s g).val
    horizontalAdjointRealization₁_smooth :=
      (associatedSphereKernelHorizontalAdjointData₁ s g).property
    verticalAdjointRealization₀ := (associatedSphereKernelVerticalAdjointData₀ s g).val
    verticalAdjointRealization₀_smooth := (associatedSphereKernelVerticalAdjointData₀ s g).property
    verticalAdjointRealization₁ := (associatedSphereKernelVerticalAdjointData₁ s g).val
    verticalAdjointRealization₁_smooth := (associatedSphereKernelVerticalAdjointData₁ s g).property
    horizontal₀_paired_limit := horizontal₀
    horizontal₁_paired_limit := horizontal₁
    vertical₀_paired_limit := vertical₀
    vertical₁_paired_limit := vertical₁
    reverseBound₀₀ := (associatedSphereKernelReverseData₀₀ s g).val
    reverseBound₀₀_nonneg := (associatedSphereKernelReverseData₀₀ s g).property.1
    reverseBound₀₀_estimate := (associatedSphereKernelReverseData₀₀ s g).property.2
    reverseBound₁₀ := (associatedSphereKernelReverseData₁₀ s g).val
    reverseBound₁₀_nonneg := (associatedSphereKernelReverseData₁₀ s g).property.1
    reverseBound₁₀_estimate := (associatedSphereKernelReverseData₁₀ s g).property.2
    reverseBound₀₁ := (associatedSphereKernelReverseData₀₁ s g).val
    reverseBound₀₁_nonneg := (associatedSphereKernelReverseData₀₁ s g).property.1
    reverseBound₀₁_estimate := (associatedSphereKernelReverseData₀₁ s g).property.2
    reverseBound₁₁ := (associatedSphereKernelReverseData₁₁ s g).val
    reverseBound₁₁_nonneg := (associatedSphereKernelReverseData₁₁ s g).property.1
    reverseBound₁₁_estimate := (associatedSphereKernelReverseData₁₁ s g).property.2 }

end KernelWitnessTypes

end AtiyahSinger
