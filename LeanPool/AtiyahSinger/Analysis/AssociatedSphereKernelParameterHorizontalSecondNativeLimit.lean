/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterHorizontalNativeLimit

/-!
# Horizontal native paired limit in the second row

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
def associatedSphereKernelHorizontalLimit₁Prefix :=
  sphereContext%[PLift.up
    (hasNativeCornerLimit_of_pairedLimits
      («D» := g.presentation₀₁.SobolevSpace 1) («D'» := g.presentation₁₁.SobolevSpace 1)
      (Zero := g.presentation₀₁.SobolevSpace 0) (Zero' := g.presentation₁₁.SobolevSpace 0)
      (X := g.nativeMetric₀₁.L2SectionSpace η) (X' := g.nativeMetric₁₁.L2SectionSpace η)
      (_sourceNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₀₁.L2SectionSpace η)))
      (_sourceInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₀₁.L2SectionSpace η)))
      (_sourceComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₀₁.L2SectionSpace η)))
      (_targetNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₁₁.L2SectionSpace η)))
      (_targetInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₁₁.L2SectionSpace η)))
      (_targetComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₁₁.L2SectionSpace η)))
      (_domainNorm := g.presentation₀₁.sobolevNormedAddCommGroup 1)
      (_domainSpace := g.presentation₀₁.sobolevNormedSpace 1)
      (_targetDomainNorm := g.presentation₁₁.sobolevNormedAddCommGroup 1)
      (_targetDomainSpace := g.presentation₁₁.sobolevNormedSpace 1)
      (_zeroNorm := g.presentation₀₁.sobolevNormedAddCommGroup 0)
      (_zeroSpace := g.presentation₀₁.sobolevNormedSpace 0)
      (_targetZeroNorm := g.presentation₁₁.sobolevNormedAddCommGroup 0)
      (_targetZeroSpace := g.presentation₁₁.sobolevNormedSpace 0)
      (j := g.presentation₀₁.smoothToSobolev 1) (j' := g.presentation₁₁.smoothToSobolev 1)
      (s := g.sectionEquiv₀₁) (s' := g.sectionEquiv₁₁)
      (out := g.nativeMetric₀₁.smoothToL2 η) (out' := g.nativeMetric₁₁.smoothToL2 η)
      (q := fun m ↦
        (associatedSphereHorizontalFamily₁ s g (associatedSphereCutoffSequence m)).toLinearMap)
      (q' := fun m ↦ ((associatedSphereHorizontalFamily₁ s g
        (associatedSphereCutoffSequence m)).metricFormalAdjoint g.nativeMetric₀₁
          g.nativeMetric₁₁).toLinearMap)
      (W := 0)
  )]

/-- The type of the first zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₁FirstType :=
  approximationComparisonCoordinateType (associatedSphereKernelHorizontalLimit₁Prefix s g)

/-- The prescribed zero-order equivalence in the required type. -/
def associatedSphereKernelHorizontalLimit₁FirstValue
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g) :
    associatedSphereKernelHorizontalLimit₁FirstType s g := by
  delta AssociatedSphereKernelZero₀₁Type at zero₀₁
  delta associatedSphereKernelHorizontalLimit₁FirstType approximationComparisonCoordinateType
  exact zero₀₁

/-- The native limit after fixing the first zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₁First
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g) :=
  PLift.up ((associatedSphereKernelHorizontalLimit₁Prefix s g).down
    (associatedSphereKernelHorizontalLimit₁FirstValue s g zero₀₁))

/-- The type of the second zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₁SecondType
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g) :=
  approximationComparisonCoordinateType (associatedSphereKernelHorizontalLimit₁First s g zero₀₁)

/-- The prescribed second zero-order equivalence in the required type. -/
def associatedSphereKernelHorizontalLimit₁SecondValue
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :
    associatedSphereKernelHorizontalLimit₁SecondType s g zero₀₁ := by
  delta AssociatedSphereKernelZero₁₁Type at zero₁₁
  delta associatedSphereKernelHorizontalLimit₁SecondType approximationComparisonCoordinateType
  exact zero₁₁

/-- The native limit after fixing both zero-order equivalences. -/
def associatedSphereKernelHorizontalLimit₁Second
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  PLift.up ((associatedSphereKernelHorizontalLimit₁First s g zero₀₁).down
    (associatedSphereKernelHorizontalLimit₁SecondValue s g zero₀₁ zero₁₁))

/-- Fix the first and second zero-order inclusions. -/
def associatedSphereKernelHorizontalLimit₁Inclusions
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  sphereContext%[PLift.up ((associatedSphereKernelHorizontalLimit₁Second s g zero₀₁ zero₁₁).down
    (g.presentation₀₁.sobolevInclusion 1 0 (by norm_num))
    (g.presentation₁₁.sobolevInclusion 1 0 (by norm_num)))]

/-- The type of the prescribed forward realization. -/
def associatedSphereKernelHorizontalLimit₁ForwardType
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelHorizontalLimit₁Inclusions s g zero₀₁ zero₁₁)

/-- The original forward operator in the required realization type. -/
def associatedSphereKernelHorizontalLimit₁ForwardValue
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :
    associatedSphereKernelHorizontalLimit₁ForwardType s g zero₀₁ zero₁₁ := by
  delta associatedSphereKernelHorizontalLimit₁ForwardType approximationComparisonCoordinateType
  exact associatedSphereHorizontalRealization₁ s g

/-- The proposition and proof after fixing the original forward horizontal realization. -/
def associatedSphereKernelHorizontalLimit₁ForwardStage
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelHorizontalLimit₁Inclusions s g zero₀₁ zero₁₁).down
      (associatedSphereKernelHorizontalLimit₁ForwardValue s g zero₀₁ zero₁₁)))

/-- Fix the original forward horizontal realization. -/
def associatedSphereKernelHorizontalLimit₁Forward
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :
    PLift (associatedSphereKernelHorizontalLimit₁ForwardStage s g zero₀₁ zero₁₁).statement :=
  ⟨(associatedSphereKernelHorizontalLimit₁ForwardStage s g zero₀₁ zero₁₁).down⟩

/-- The type of the prescribed adjoint realization. -/
def associatedSphereKernelHorizontalLimit₁AdjointType
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelHorizontalLimit₁Forward s g zero₀₁ zero₁₁)

/-- The literal adjoint in the required realization type. -/
def associatedSphereKernelHorizontalLimit₁AdjointValue
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g) :
    associatedSphereKernelHorizontalLimit₁AdjointType s g zero₀₁ zero₁₁ := by
  delta AssociatedSphereKernelHorizontalAdjoint₁Type at adjoint
  delta associatedSphereKernelHorizontalLimit₁AdjointType approximationComparisonCoordinateType
  exact adjoint

/-- Record the proposition and proof with both horizontal realizations fixed. -/
def associatedSphereKernelHorizontalLimit₁RealizationsStage
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelHorizontalLimit₁Forward s g zero₀₁ zero₁₁).down
      (associatedSphereKernelHorizontalLimit₁AdjointValue s g zero₀₁ zero₁₁ adjoint)))

/-- Fix the original horizontal realization and its literal adjoint. -/
def associatedSphereKernelHorizontalLimit₁Realizations
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g) :
    PLift (associatedSphereKernelHorizontalLimit₁RealizationsStage s g
      zero₀₁ zero₁₁ adjoint).statement :=
  ⟨(associatedSphereKernelHorizontalLimit₁RealizationsStage s g
    zero₀₁ zero₁₁ adjoint).down⟩

/-- The limit proposition required by the fixed maps. -/
def associatedSphereKernelHorizontalLimit₁Required
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g) :=
  approximationComparisonPremise
    (associatedSphereKernelHorizontalLimit₁Realizations s g zero₀₁ zero₁₁ adjoint)

/-- Both formulations use the same operators and convergence data. -/
theorem associatedSphereKernelHorizontalLimit₁RequiredEq
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g) :
    associatedSphereKernelHorizontalPaired₁ s g zero₀₁ zero₁₁ adjoint =
      associatedSphereKernelHorizontalLimit₁Required s g zero₀₁ zero₁₁ adjoint := by
  delta associatedSphereKernelHorizontalPaired₁
    associatedSphereKernelHorizontalCompletion₁ associatedSphereKernelHorizontalApproximation₁
    HasNativeCornerPairedLimits associatedSphereKernelHorizontalLimit₁Required
    approximationComparisonPremise
  rfl

/-- The kernel witness supplies the paired limit with the Hilbert-space compositions. -/
def associatedSphereKernelParameterHorizontalLimit₁Native
    (zero₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (zero₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (limit : associatedSphereKernelHorizontalPaired₁ s g zero₀₁ zero₁₁ adjoint) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelHorizontalLimit₁Realizations s g zero₀₁ zero₁₁ adjoint) limit
    (associatedSphereKernelHorizontalLimit₁RequiredEq s g zero₀₁ zero₁₁ adjoint))

end KernelParameter

end AtiyahSinger
