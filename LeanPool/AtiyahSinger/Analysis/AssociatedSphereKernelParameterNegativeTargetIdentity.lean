/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterPositiveTargetIdentity

/-!
# Negative target smooth-coordinate identity

Use the prescribed zero-order negative target coordinate in the index comparison.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

open Lean Meta Elab Tactic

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
local notation "kPlus" => sums.metricPlus
local notation "kMinus" => sums.metricMinus
local notation "Dplus" => sums.presentationPlus
local notation "Dminus" => sums.presentationMinus
local notation "KFamily" => sums.cutoffFamily
local notation "hKmodel" => sums.cutoff_blocks
local notation "hKadjmodel" => sums.adjoint_cutoff_blocks

local notation "epsSeq" => associatedSphereCutoffSequence

variable (coordinates : AssociatedSphereCoordinateWitness s g sums)
  (kernel : AssociatedSphereKernelWitness s g sums)

local notation "hPsiMinus" => coordinates.psiMinus_smooth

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

/-- The negative smooth-coordinate identity required by the comparison. -/
def associatedSphereKernelParameterNegativeTargetIdentityExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterPositiveTargetIdentity s g sums coordinates kernel)

/-- The original smooth-coordinate identity supplied by the chosen coordinates. -/
def associatedSphereKernelParameterNegativeTargetIdentityGiven :=
  type_of% (coordinates.psiMinus_smooth)

/-- The supplied pointwise coordinate identity maps. -/
def associatedSphereKernelParameterNegativeTargetIdentityGivenMaps :=
  associatedSphereSmoothCoordinateMaps%[associatedSphereKernelParameterNegativeTargetIdentityGiven
    s g sums coordinates]

/-- The pointwise maps in the required smooth-coordinate identity. -/
def associatedSphereKernelParameterNegativeTargetIdentityExpectedMaps :=
  associatedSphereSmoothCoordinateMaps%[
    associatedSphereKernelParameterNegativeTargetIdentityExpected
    s g sums coordinates kernel]

/-- The negative zero-order equivalence is unchanged by the canonical type identification. -/
theorem associatedSphereKernelNegativeTargetCanonicalCastEq :
    associatedSphereKernelNegativeTargetIndexCoordinate s g sums coordinates =
      associatedSphereKernelNegativeTargetEquiv s g sums coordinates := by
  delta associatedSphereKernelNegativeTargetIndexCoordinate
  exact cast_eq _ _

/-- The prescribed coordinate is unchanged by the fixed comparison type identification. -/
theorem associatedSphereKernelNegativeTargetFixedCastHEq :
    HEq (cast (associatedSphereKernelCornerIndexNegativeTargetTypeEq s g sums coordinates kernel)
      (associatedSphereKernelNegativeTargetIndexCoordinate s g sums coordinates))
      (associatedSphereKernelNegativeTargetIndexCoordinate s g sums coordinates) :=
  cast_heq _ _

/-- Both identities use the same coordinate map. -/
theorem associatedSphereKernelParameterNegativeTargetIdentityCoordinateEq :
    HEq (associatedSphereKernelParameterNegativeTargetIdentityGivenMaps s g sums coordinates).1
      (associatedSphereKernelParameterNegativeTargetIdentityExpectedMaps
        s g sums coordinates kernel).1 := by
  associatedSphereCoordinateCoeHEq
    ((associatedSphereKernelNegativeTargetFixedCastHEq s g sums coordinates kernel).trans
      (heq_of_eq (associatedSphereKernelNegativeTargetCanonicalCastEq s g sums coordinates))).symm

/-- Both identities use the same native smooth sections. -/
theorem associatedSphereKernelParameterNegativeTargetIdentitySmoothEq :
    (associatedSphereKernelParameterNegativeTargetIdentityGivenMaps s g sums coordinates).2.1 =
      (associatedSphereKernelParameterNegativeTargetIdentityExpectedMaps
        s g sums coordinates kernel).2.1 := by
  rfl

/-- Both identities use the same target coordinates. -/
theorem associatedSphereKernelParameterNegativeTargetIdentityRightEq :
    (associatedSphereKernelParameterNegativeTargetIdentityGivenMaps s g sums coordinates).2.2 =
      (associatedSphereKernelParameterNegativeTargetIdentityExpectedMaps
        s g sums coordinates kernel).2.2 := by
  rfl

/-- The supplied smooth-coordinate identity is the prescribed one. -/
theorem associatedSphereKernelParameterNegativeTargetIdentityEq :
    associatedSphereKernelParameterNegativeTargetIdentityGiven s g sums coordinates =
      associatedSphereKernelParameterNegativeTargetIdentityExpected
        s g sums coordinates kernel := by
  exact smoothCoordinateIdentity_eq_of_components
    (associatedSphereKernelParameterNegativeTargetIdentityCoordinateEq s g sums coordinates kernel)
    (associatedSphereKernelParameterNegativeTargetIdentitySmoothEq s g sums coordinates kernel)
    (associatedSphereKernelParameterNegativeTargetIdentityRightEq s g sums coordinates kernel)

/-- The proposition and proof after using the negative target smooth-coordinate identity. -/
def associatedSphereKernelParameterCoordinateIdentitiesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage
    (specializeApproximationPremise
      (associatedSphereKernelParameterPositiveTargetIdentity s g sums coordinates kernel) hPsiMinus
      (associatedSphereKernelParameterNegativeTargetIdentityEq s g sums coordinates kernel))

/-- The comparison after using the negative target smooth-coordinate identity. -/
def associatedSphereKernelParameterCoordinateIdentities :
    PLift (associatedSphereKernelParameterCoordinateIdentitiesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterCoordinateIdentitiesStage
    s g sums coordinates kernel).down⟩

end KernelParameter

end AtiyahSinger
