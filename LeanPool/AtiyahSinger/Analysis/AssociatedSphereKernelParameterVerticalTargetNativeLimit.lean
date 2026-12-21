/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterHorizontalNativeLimit

/-!
# Vertical native paired limit in the second column

Identify the fixed native paired limit with the Hilbert-space compositions.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Filter
open scoped Topology

section KernelParameter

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

/-! The local instances are the same canonical models used in the original core call. -/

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

local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus


variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)


-- These terms use the atlas and measure supplied by the current seed.
local macro "sphereContext%[" t:term "]" : term => do
  let principal := Lean.mkIdent `S
  let measure := Lean.mkIdent `μ
  let seed := Lean.mkIdent `s
  let baseDimension := Lean.mkIdent `n
  let sphereDimension := Lean.mkIdent `r
  let base := Lean.mkIdent `B
  `(letI : IsSmoothPositiveMeasure (n := $sphereDimension) ν :=
    ($seed).fiberMeasure_smooth
   letI : IsFiniteMeasure ν := isFiniteMeasure_of_smoothPositiveMeasure (n :=
     $sphereDimension) ν
   letI : TopologicalSpace (TotalSpace Unit (E).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : TopologicalSpace (TotalSpace Unit (E').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : TopologicalSpace (TotalSpace Unit (F).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : TopologicalSpace (TotalSpace Unit (F').Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : IsFiniteRank (E).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber
   letI : IsFiniteRank (E').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber
   letI : IsFiniteRank (F).Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber
   letI : IsFiniteRank (F').Fiber :=
     isFiniteRank_model (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber
   letI : ∀ x : $base, FiniteDimensional ℂ ((E).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber x
   letI : ∀ x : $base, FiniteDimensional ℂ ((E').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F).Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F).rank)) (F).Fiber x
   letI : ∀ x : Y, FiniteDimensional ℂ ((F').Fiber x) :=
     fun x ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (F').rank)) (F').Fiber x
   letI : TopologicalSpace (TotalSpace Unit T) :=
     pullbackTensorTotalTopology πS (E).Fiber D
   letI : TopologicalSpace (TotalSpace Unit U) :=
     pullbackTensorTotalTopology πS (E').Fiber D
   letI : TopologicalSpace (TotalSpace Unit T') :=
     pullbackTensorTotalTopology πS (E).Fiber D'
   letI : TopologicalSpace (TotalSpace Unit U') :=
     pullbackTensorTotalTopology πS (E').Fiber D'
   letI : IsFiniteMeasure $measure :=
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
   letI : TopologicalSpace (TotalSpace Unit (N₀₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₀).rank)) (N₀₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₀).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₀).rank)) (N₁₀).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₀₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₀₁).rank)) (N₀₁).Fiber
   letI : TopologicalSpace (TotalSpace Unit (N₁₁).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (N₁₁).rank)) (N₁₁).Fiber
   letI : ∀ z : Z, FiniteDimensional ℂ ((E).Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E).rank)) (E).Fiber (πS z)
   letI : ∀ z : Z, FiniteDimensional ℂ ((E').Fiber (πS z)) :=
     fun z ↦ VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin (E').rank)) (E').Fiber (πS z)
   letI : IsFiniteRank D := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ
   letI : IsFiniteRank D' := isFiniteRank_associatedEquivariant ($principal).toIsPrincipalBundle σ'
   letI : ∀ z : Z, FiniteDimensional ℂ (D z) :=
     fun z ↦ finite_fiber («E» := D) z
   letI : ∀ z : Z, FiniteDimensional ℂ (D' z) :=
     fun z ↦ finite_fiber («E» := D') z
   letI : TopologicalSpace (TotalSpace Unit (Nplus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nplus).rank)) (Nplus).Fiber
   letI : TopologicalSpace (TotalSpace Unit (Nminus).Fiber) :=
     modelTopology (EuclideanSpace ℂ (Fin (Nminus).rank)) (Nminus).Fiber
   $t)

/-- The fixed native corner comparison before its zero-order equivalences. -/
def associatedSphereKernelVerticalLimit₁Prefix :=
  sphereContext%[PLift.up
    (hasNativeCornerLimit_of_pairedLimits
      («D» := g.presentation₁₀.SobolevSpace 1) («D'» := g.presentation₁₁.SobolevSpace 1)
      (Zero := g.presentation₁₀.SobolevSpace 0) (Zero' := g.presentation₁₁.SobolevSpace 0)
      (X := g.nativeMetric₁₀.L2SectionSpace η) (X' := g.nativeMetric₁₁.L2SectionSpace η)
      (_sourceNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₁₀.L2SectionSpace η)))
      (_sourceInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₁₀.L2SectionSpace η)))
      (_sourceComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₁₀.L2SectionSpace η)))
      (_targetNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₁₁.L2SectionSpace η)))
      (_targetInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₁₁.L2SectionSpace η)))
      (_targetComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₁₁.L2SectionSpace η)))
      (_domainNorm := g.presentation₁₀.sobolevNormedAddCommGroup 1)
      (_domainSpace := g.presentation₁₀.sobolevNormedSpace 1)
      (_targetDomainNorm := g.presentation₁₁.sobolevNormedAddCommGroup 1)
      (_targetDomainSpace := g.presentation₁₁.sobolevNormedSpace 1)
      (_zeroNorm := g.presentation₁₀.sobolevNormedAddCommGroup 0)
      (_zeroSpace := g.presentation₁₀.sobolevNormedSpace 0)
      (_targetZeroNorm := g.presentation₁₁.sobolevNormedAddCommGroup 0)
      (_targetZeroSpace := g.presentation₁₁.sobolevNormedSpace 0)
      (j := g.presentation₁₀.smoothToSobolev 1) (j' := g.presentation₁₁.smoothToSobolev 1)
      (s := g.sectionEquiv₁₀) (s' := g.sectionEquiv₁₁)
      (out := g.nativeMetric₁₀.smoothToL2 η) (out' := g.nativeMetric₁₁.smoothToL2 η)
      (q := fun m ↦
        (associatedSphereVerticalFamily₁ s g (associatedSphereCutoffSequence m)).toLinearMap)
      (q' := fun m ↦ ((associatedSphereVerticalFamily₁ s g
        (associatedSphereCutoffSequence m)).metricFormalAdjoint g.nativeMetric₁₀
          g.nativeMetric₁₁).toLinearMap)
      (W := associatedSphereVerticalResidualRealization₁ s g)
  )]

/-- The type of the first zero-order equivalence. -/
def associatedSphereKernelVerticalLimit₁FirstType :=
  approximationComparisonCoordinateType (associatedSphereKernelVerticalLimit₁Prefix s g)

/-- The prescribed zero-order equivalence in the required type. -/
def associatedSphereKernelVerticalLimit₁FirstValue
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :
    associatedSphereKernelVerticalLimit₁FirstType s g := by
  delta AssociatedSphereKernelZero₁₀Type at zero₁₀
  delta associatedSphereKernelVerticalLimit₁FirstType approximationComparisonCoordinateType
  exact zero₁₀

/-- The native limit after fixing the first zero-order equivalence. -/
def associatedSphereKernelVerticalLimit₁First
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  PLift.up ((associatedSphereKernelVerticalLimit₁Prefix s g).down
    (associatedSphereKernelVerticalLimit₁FirstValue s g zero₁₀))

/-- The type of the second zero-order equivalence. -/
def associatedSphereKernelVerticalLimit₁SecondType
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  approximationComparisonCoordinateType (associatedSphereKernelVerticalLimit₁First s g zero₁₀)

/-- The prescribed second zero-order equivalence in the required type. -/
def associatedSphereKernelVerticalLimit₁SecondValue
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :
    associatedSphereKernelVerticalLimit₁SecondType s g zero₁₀ := by
  delta AssociatedSphereKernelZero₁₁Type at zero₁₁
  delta associatedSphereKernelVerticalLimit₁SecondType approximationComparisonCoordinateType
  exact zero₁₁

/-- The native limit after fixing both zero-order equivalences. -/
def associatedSphereKernelVerticalLimit₁Second
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  PLift.up ((associatedSphereKernelVerticalLimit₁First s g zero₁₀).down
    (associatedSphereKernelVerticalLimit₁SecondValue s g zero₁₀ zero₁₁))

/-- Fix the first and second zero-order inclusions. -/
def associatedSphereKernelVerticalLimit₁Inclusions
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[PLift.up ((associatedSphereKernelVerticalLimit₁Second s g zero₁₀ zero₁₁).down
    (g.presentation₁₀.sobolevInclusion 1 0 (by norm_num))
    (g.presentation₁₁.sobolevInclusion 1 0 (by norm_num)))]

/-- The type of the prescribed forward realization. -/
def associatedSphereKernelVerticalLimit₁ForwardType
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelVerticalLimit₁Inclusions s g zero₁₀ zero₁₁)

/-- The original forward operator in the required realization type. -/
def associatedSphereKernelVerticalLimit₁ForwardValue
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g) :
    associatedSphereKernelVerticalLimit₁ForwardType s g zero₁₀ zero₁₁ := by
  delta AssociatedSphereKernelVertical₁Type at forward
  delta associatedSphereKernelVerticalLimit₁ForwardType approximationComparisonCoordinateType
  exact forward

/-- The proposition and proof after fixing the original forward vertical realization. -/
def associatedSphereKernelVerticalLimit₁ForwardStage
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g) : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelVerticalLimit₁Inclusions s g zero₁₀ zero₁₁).down
      (associatedSphereKernelVerticalLimit₁ForwardValue s g zero₁₀ zero₁₁ forward)))

/-- Fix the original forward vertical realization. -/
def associatedSphereKernelVerticalLimit₁Forward
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g) :
    PLift (associatedSphereKernelVerticalLimit₁ForwardStage s g zero₁₀ zero₁₁ forward).statement :=
  ⟨(associatedSphereKernelVerticalLimit₁ForwardStage s g zero₁₀ zero₁₁ forward).down⟩

/-- The type of the prescribed adjoint realization. -/
def associatedSphereKernelVerticalLimit₁AdjointType
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelVerticalLimit₁Forward s g zero₁₀ zero₁₁ forward)

/-- The literal adjoint in the required realization type. -/
def associatedSphereKernelVerticalLimit₁AdjointValue
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g) :
    associatedSphereKernelVerticalLimit₁AdjointType s g zero₁₀ zero₁₁ forward := by
  delta AssociatedSphereKernelVerticalAdjoint₁Type at adjoint
  delta associatedSphereKernelVerticalLimit₁AdjointType approximationComparisonCoordinateType
  exact adjoint

/-- Record the proposition and proof with both vertical realizations fixed. -/
def associatedSphereKernelVerticalLimit₁RealizationsStage
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelVerticalLimit₁Forward s g zero₁₀ zero₁₁ forward).down
      (associatedSphereKernelVerticalLimit₁AdjointValue s g zero₁₀ zero₁₁ forward adjoint)))

/-- Fix the original vertical realization and its literal adjoint. -/
def associatedSphereKernelVerticalLimit₁Realizations
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g) :
    PLift (associatedSphereKernelVerticalLimit₁RealizationsStage s g
      zero₁₀ zero₁₁ forward adjoint).statement :=
  ⟨(associatedSphereKernelVerticalLimit₁RealizationsStage s g
    zero₁₀ zero₁₁ forward adjoint).down⟩

/-- The limit proposition required by the fixed maps. -/
def associatedSphereKernelVerticalLimit₁Required
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g) :=
  approximationComparisonPremise
    (associatedSphereKernelVerticalLimit₁Realizations s g zero₁₀ zero₁₁ forward adjoint)

/-- Both formulations use the same operators and convergence data. -/
theorem associatedSphereKernelVerticalLimit₁RequiredEq
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g) :
    associatedSphereKernelVerticalPaired₁ s g zero₁₀ zero₁₁ forward adjoint =
      associatedSphereKernelVerticalLimit₁Required s g zero₁₀ zero₁₁ forward adjoint := by
  delta associatedSphereKernelVerticalPaired₁
    associatedSphereKernelVerticalCompletion₁ associatedSphereKernelVerticalApproximation₁
    HasNativeCornerPairedLimits associatedSphereKernelVerticalLimit₁Required
    approximationComparisonPremise
  rfl

/-- The kernel witness supplies the paired limit with the Hilbert-space compositions. -/
def associatedSphereKernelParameterVerticalLimit₁Native
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (forward : AssociatedSphereKernelVertical₁Type s g)
    (adjoint : AssociatedSphereKernelVerticalAdjoint₁Type s g)
    (limit : associatedSphereKernelVerticalPaired₁ s g zero₁₀ zero₁₁ forward adjoint) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelVerticalLimit₁Realizations s g zero₁₀ zero₁₁ forward adjoint) limit
    (associatedSphereKernelVerticalLimit₁RequiredEq s g zero₁₀ zero₁₁ forward adjoint))

end KernelParameter

end AtiyahSinger
