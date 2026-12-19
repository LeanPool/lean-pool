/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterResidualRows

/-!
# Horizontal native paired limit in the first row

Identify the fixed native paired limit with the Hilbert-space compositions.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Filter
open scoped Topology

/-- Express paired native limits using the corresponding Hilbert-space compositions. -/
theorem hasNativeCornerLimit_of_pairedLimits
    {C C' D D' S S' X X' Zero Zero' : Type*}
    [AddCommGroup C] [Module ℂ C] [AddCommGroup C'] [Module ℂ C']
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    [_domainNorm : NormedAddCommGroup D] [_domainSpace : NormedSpace ℂ D]
    [_targetDomainNorm : NormedAddCommGroup D'] [_targetDomainSpace : NormedSpace ℂ D']
    [_sourceNorm : NormedAddCommGroup X] [_sourceInner : InnerProductSpace ℂ X]
    [_sourceComplete : CompleteSpace X] [_targetNorm : NormedAddCommGroup X']
    [_targetInner : InnerProductSpace ℂ X'] [_targetComplete : CompleteSpace X']
    [_zeroNorm : NormedAddCommGroup Zero] [_zeroSpace : NormedSpace ℂ Zero]
    [_targetZeroNorm : NormedAddCommGroup Zero'] [_targetZeroSpace : NormedSpace ℂ Zero']
    {j : C →ₗ[ℂ] D} {j' : C' →ₗ[ℂ] D'} {s : C ≃ₗ[ℂ] S} {s' : C' ≃ₗ[ℂ] S'}
    {out : S →ₗ[ℂ] X} {out' : S' →ₗ[ℂ] X'}
    {q : ℕ → S →ₗ[ℂ] S'} {q' : ℕ → S' →ₗ[ℂ] S} {W : X →L[ℂ] X'}
    (sourceZero : Zero ≃L[ℂ] X) (targetZero : Zero' ≃L[ℂ] X')
    (sourceInclusion : D →L[ℂ] Zero) (targetInclusion : D' →L[ℂ] Zero')
    (forwardRealization : D →L[ℂ] Zero') (reverseRealization : D' →L[ℂ] Zero)
    (h : HasNativePairedLimits (atTop : Filter ℕ) j j'
      (fun m u ↦ out' (q m (s u))) (fun m u ↦ out (q' m (s' u)))
      sourceZero targetZero sourceInclusion targetInclusion
      forwardRealization reverseRealization W) :
    HasNativeCornerLimit j j' s s' out out' q q' W
      (sourceZero.toContinuousLinearMap.comp sourceInclusion)
      (targetZero.toContinuousLinearMap.comp targetInclusion)
      (targetZero.toContinuousLinearMap.comp forwardRealization)
      (sourceZero.toContinuousLinearMap.comp reverseRealization) := h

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

/-- The antecedent still required by a staged comparison. -/
def approximationComparisonPremise {Premise Conclusion : Prop}
    (_comparison : PLift (Premise → Conclusion)) : Prop := Premise

/-- The fixed native corner comparison before its zero-order equivalences. -/
def associatedSphereKernelHorizontalLimit₀Prefix :=
  sphereContext%[PLift.up
    (hasNativeCornerLimit_of_pairedLimits
      («D» := g.presentation₀₀.SobolevSpace 1) («D'» := g.presentation₁₀.SobolevSpace 1)
      (Zero := g.presentation₀₀.SobolevSpace 0) (Zero' := g.presentation₁₀.SobolevSpace 0)
      (X := g.nativeMetric₀₀.L2SectionSpace η) (X' := g.nativeMetric₁₀.L2SectionSpace η)
      (_sourceNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₀₀.L2SectionSpace η)))
      (_sourceInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₀₀.L2SectionSpace η)))
      (_sourceComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₀₀.L2SectionSpace η)))
      (_targetNorm := inferInstanceAs (NormedAddCommGroup (g.nativeMetric₁₀.L2SectionSpace η)))
      (_targetInner := inferInstanceAs (InnerProductSpace ℂ (g.nativeMetric₁₀.L2SectionSpace η)))
      (_targetComplete := inferInstanceAs (CompleteSpace (g.nativeMetric₁₀.L2SectionSpace η)))
      (_domainNorm := g.presentation₀₀.sobolevNormedAddCommGroup 1)
      (_domainSpace := g.presentation₀₀.sobolevNormedSpace 1)
      (_targetDomainNorm := g.presentation₁₀.sobolevNormedAddCommGroup 1)
      (_targetDomainSpace := g.presentation₁₀.sobolevNormedSpace 1)
      (_zeroNorm := g.presentation₀₀.sobolevNormedAddCommGroup 0)
      (_zeroSpace := g.presentation₀₀.sobolevNormedSpace 0)
      (_targetZeroNorm := g.presentation₁₀.sobolevNormedAddCommGroup 0)
      (_targetZeroSpace := g.presentation₁₀.sobolevNormedSpace 0)
      (j := g.presentation₀₀.smoothToSobolev 1) (j' := g.presentation₁₀.smoothToSobolev 1)
      (s := g.sectionEquiv₀₀) (s' := g.sectionEquiv₁₀)
      (out := g.nativeMetric₀₀.smoothToL2 η) (out' := g.nativeMetric₁₀.smoothToL2 η)
      (q := fun m ↦
        (associatedSphereHorizontalFamily₀ s g (associatedSphereCutoffSequence m)).toLinearMap)
      (q' := fun m ↦ ((associatedSphereHorizontalFamily₀ s g
        (associatedSphereCutoffSequence m)).metricFormalAdjoint g.nativeMetric₀₀
          g.nativeMetric₁₀).toLinearMap)
      (W := 0)
  )]

/-- The type of the first zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₀FirstType :=
  approximationComparisonCoordinateType (associatedSphereKernelHorizontalLimit₀Prefix s g)

/-- The prescribed zero-order equivalence in the required type. -/
def associatedSphereKernelHorizontalLimit₀FirstValue
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g) :
    associatedSphereKernelHorizontalLimit₀FirstType s g := by
  delta AssociatedSphereKernelZero₀₀Type at zero₀₀
  delta associatedSphereKernelHorizontalLimit₀FirstType approximationComparisonCoordinateType
  exact zero₀₀

/-- The native limit after fixing the first zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₀First
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g) :=
  PLift.up ((associatedSphereKernelHorizontalLimit₀Prefix s g).down
    (associatedSphereKernelHorizontalLimit₀FirstValue s g zero₀₀))

/-- The type of the second zero-order equivalence. -/
def associatedSphereKernelHorizontalLimit₀SecondType
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g) :=
  approximationComparisonCoordinateType (associatedSphereKernelHorizontalLimit₀First s g zero₀₀)

/-- The prescribed second zero-order equivalence in the required type. -/
def associatedSphereKernelHorizontalLimit₀SecondValue
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :
    associatedSphereKernelHorizontalLimit₀SecondType s g zero₀₀ := by
  delta AssociatedSphereKernelZero₁₀Type at zero₁₀
  delta associatedSphereKernelHorizontalLimit₀SecondType approximationComparisonCoordinateType
  exact zero₁₀

/-- The native limit after fixing both zero-order equivalences. -/
def associatedSphereKernelHorizontalLimit₀Second
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  PLift.up ((associatedSphereKernelHorizontalLimit₀First s g zero₀₀).down
    (associatedSphereKernelHorizontalLimit₀SecondValue s g zero₀₀ zero₁₀))

/-- Fix the first and second zero-order inclusions. -/
def associatedSphereKernelHorizontalLimit₀Inclusions
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  sphereContext%[PLift.up ((associatedSphereKernelHorizontalLimit₀Second s g zero₀₀ zero₁₀).down
    (g.presentation₀₀.sobolevInclusion 1 0 (by norm_num))
    (g.presentation₁₀.sobolevInclusion 1 0 (by norm_num)))]

/-- The type of the prescribed forward realization. -/
def associatedSphereKernelHorizontalLimit₀ForwardType
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelHorizontalLimit₀Inclusions s g zero₀₀ zero₁₀)

/-- The original forward operator in the required realization type. -/
def associatedSphereKernelHorizontalLimit₀ForwardValue
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :
    associatedSphereKernelHorizontalLimit₀ForwardType s g zero₀₀ zero₁₀ := by
  delta associatedSphereKernelHorizontalLimit₀ForwardType approximationComparisonCoordinateType
  exact associatedSphereHorizontalRealization₀ s g

/-- The proposition and proof after fixing the original forward horizontal realization. -/
def associatedSphereKernelHorizontalLimit₀ForwardStage
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) : AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelHorizontalLimit₀Inclusions s g zero₀₀ zero₁₀).down
      (associatedSphereKernelHorizontalLimit₀ForwardValue s g zero₀₀ zero₁₀)))

/-- Fix the original forward horizontal realization. -/
def associatedSphereKernelHorizontalLimit₀Forward
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :
    PLift (associatedSphereKernelHorizontalLimit₀ForwardStage s g zero₀₀ zero₁₀).statement :=
  ⟨(associatedSphereKernelHorizontalLimit₀ForwardStage s g zero₀₀ zero₁₀).down⟩

/-- The type of the prescribed adjoint realization. -/
def associatedSphereKernelHorizontalLimit₀AdjointType
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g) :=
  approximationComparisonCoordinateType
    (associatedSphereKernelHorizontalLimit₀Forward s g zero₀₀ zero₁₀)

/-- The literal adjoint in the required realization type. -/
def associatedSphereKernelHorizontalLimit₀AdjointValue
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g) :
    associatedSphereKernelHorizontalLimit₀AdjointType s g zero₀₀ zero₁₀ := by
  delta AssociatedSphereKernelHorizontalAdjoint₀Type at adjoint
  delta associatedSphereKernelHorizontalLimit₀AdjointType approximationComparisonCoordinateType
  exact adjoint

/-- Record the proposition and proof with both horizontal realizations fixed. -/
def associatedSphereKernelHorizontalLimit₀RealizationsStage
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (PLift.up
    ((associatedSphereKernelHorizontalLimit₀Forward s g zero₀₀ zero₁₀).down
      (associatedSphereKernelHorizontalLimit₀AdjointValue s g zero₀₀ zero₁₀ adjoint)))

/-- Fix the original horizontal realization and its literal adjoint. -/
def associatedSphereKernelHorizontalLimit₀Realizations
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g) :
    PLift (associatedSphereKernelHorizontalLimit₀RealizationsStage s g
      zero₀₀ zero₁₀ adjoint).statement :=
  ⟨(associatedSphereKernelHorizontalLimit₀RealizationsStage s g
    zero₀₀ zero₁₀ adjoint).down⟩

/-- The limit proposition required by the fixed maps. -/
def associatedSphereKernelHorizontalLimit₀Required
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g) :=
  approximationComparisonPremise
    (associatedSphereKernelHorizontalLimit₀Realizations s g zero₀₀ zero₁₀ adjoint)

/-- Both formulations use the same operators and convergence data. -/
theorem associatedSphereKernelHorizontalLimit₀RequiredEq
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g) :
    associatedSphereKernelHorizontalPaired₀ s g zero₀₀ zero₁₀ adjoint =
      associatedSphereKernelHorizontalLimit₀Required s g zero₀₀ zero₁₀ adjoint := by
  delta associatedSphereKernelHorizontalPaired₀
    associatedSphereKernelHorizontalCompletion₀ associatedSphereKernelHorizontalApproximation₀
    HasNativeCornerPairedLimits associatedSphereKernelHorizontalLimit₀Required
    approximationComparisonPremise
  rfl

/-- Specialize the comparison using an explicitly identified antecedent. -/
def specializeApproximationPremise {Given Premise Conclusion : Prop}
    (comparison : PLift (Premise → Conclusion)) (proof : Given) (premiseEq : Given = Premise) :
    PLift Conclusion :=
  ⟨comparison.down (Eq.mp premiseEq proof)⟩

/-- The kernel witness supplies the paired limit with the Hilbert-space compositions. -/
def associatedSphereKernelParameterHorizontalLimit₀Native
    (zero₀₀ : AssociatedSphereKernelZero₀₀Type s g)
    (zero₁₀ : AssociatedSphereKernelZero₁₀Type s g)
    (adjoint : AssociatedSphereKernelHorizontalAdjoint₀Type s g)
    (limit : associatedSphereKernelHorizontalPaired₀ s g zero₀₀ zero₁₀ adjoint) :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelHorizontalLimit₀Realizations s g zero₀₀ zero₁₀ adjoint) limit
    (associatedSphereKernelHorizontalLimit₀RequiredEq s g zero₀₀ zero₁₀ adjoint))

end KernelParameter

end AtiyahSinger
