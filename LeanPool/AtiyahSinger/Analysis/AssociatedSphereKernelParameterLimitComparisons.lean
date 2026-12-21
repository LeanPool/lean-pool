/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelParameterNegativeTargetIdentity

/-!
# Sobolev and block realization comparisons

Use the smooth-coordinate identities and the literal Sobolev and signed block identities.
-/

@[expose] public noncomputable section


namespace AtiyahSinger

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

/-- The identity required by the fixed forward operator. -/
def associatedSphereKernelParameterForwardRealizationIdentityExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterCoordinateIdentities s g sums coordinates kernel)

/-- The actual forward cutoff operator satisfies the required identity. -/
theorem associatedSphereKernelParameterForwardRealizationIdentityProof :
    associatedSphereKernelParameterForwardRealizationIdentityExpected s g sums coordinates kernel :=
  sphereContext%[by
    delta associatedSphereKernelParameterForwardRealizationIdentityExpected
      approximationComparisonPremise
    intro m w
    exact (KFamily (epsSeq m)).sobolevRealization_smoothToSobolev Dplus Dminus 1 0 (by norm_num) w]

/-- The proposition and proof after using the forward smooth-to-Sobolev realization identity. -/
def associatedSphereKernelParameterForwardRealizationIdentityStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterCoordinateIdentities s g sums coordinates kernel)
    (associatedSphereKernelParameterForwardRealizationIdentityProof
      s g sums coordinates kernel) rfl)

/-- The comparison after using the forward smooth-to-Sobolev realization identity. -/
def associatedSphereKernelParameterForwardRealizationIdentity :
    PLift (associatedSphereKernelParameterForwardRealizationIdentityStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterForwardRealizationIdentityStage
    s g sums coordinates kernel).down⟩

/-- The identity required by the fixed metric-adjoint operator. -/
def associatedSphereKernelParameterRealizationIdentitiesExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterForwardRealizationIdentity s g sums coordinates kernel)

/-- The actual adjoint cutoff operator satisfies the required identity. -/
theorem associatedSphereKernelParameterRealizationIdentitiesProof :
    associatedSphereKernelParameterRealizationIdentitiesExpected s g sums coordinates kernel :=
  sphereContext%[by
    delta associatedSphereKernelParameterRealizationIdentitiesExpected
      approximationComparisonPremise
    intro m w
    let Pa := (KFamily (epsSeq m)).metricFormalAdjoint kPlus kMinus
    exact Pa.sobolevRealization_smoothToSobolev Dminus Dplus 1 0 (by norm_num) w]

/-- The proposition and proof after using both smooth-to-Sobolev realization identities. -/
def associatedSphereKernelParameterRealizationIdentitiesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterForwardRealizationIdentity s g sums coordinates kernel)
    (associatedSphereKernelParameterRealizationIdentitiesProof
      s g sums coordinates kernel) rfl)

/-- The comparison after using both smooth-to-Sobolev realization identities. -/
def associatedSphereKernelParameterRealizationIdentities :
    PLift (associatedSphereKernelParameterRealizationIdentitiesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterRealizationIdentitiesStage
    s g sums coordinates kernel).down⟩

/-- The identity required by the prescribed forward signed block operator. -/
def associatedSphereKernelParameterForwardBlockIdentityExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterRealizationIdentities s g sums coordinates kernel)

/-- The selected cutoff family has the original signed forward block action. -/
theorem associatedSphereKernelParameterForwardBlockIdentityProof :
    associatedSphereKernelParameterForwardBlockIdentityExpected s g sums coordinates kernel :=
  sphereContext%[by
    delta associatedSphereKernelParameterForwardBlockIdentityExpected
      approximationComparisonPremise
    intro m a b
    exact hKmodel (epsSeq m) a b]

/-- The proposition and proof after using the forward signed block identity. -/
def associatedSphereKernelParameterForwardBlockIdentityStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterRealizationIdentities s g sums coordinates kernel)
    (associatedSphereKernelParameterForwardBlockIdentityProof
      s g sums coordinates kernel) rfl)

/-- The comparison after using the forward signed block identity. -/
def associatedSphereKernelParameterForwardBlockIdentity :
    PLift (associatedSphereKernelParameterForwardBlockIdentityStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterForwardBlockIdentityStage
    s g sums coordinates kernel).down⟩

/-- The identity required by the prescribed adjoint signed block operator. -/
def associatedSphereKernelParameterBlockIdentitiesExpected :=
  approximationComparisonPremise
    (associatedSphereKernelParameterForwardBlockIdentity s g sums coordinates kernel)

/-- The selected metric-adjoint family has the original signed adjoint block action. -/
theorem associatedSphereKernelParameterBlockIdentitiesProof :
    associatedSphereKernelParameterBlockIdentitiesExpected s g sums coordinates kernel :=
  sphereContext%[by
    delta associatedSphereKernelParameterBlockIdentitiesExpected
      approximationComparisonPremise
    intro m a b
    exact hKadjmodel (epsSeq m) a b]

/-- The proposition and proof after using both signed block identities. -/
def associatedSphereKernelParameterBlockIdentitiesStage :
    AssociatedSphereKernelComparisonStage :=
  associatedSphereKernelComparisonStage (specializeApproximationPremise
    (associatedSphereKernelParameterForwardBlockIdentity s g sums coordinates kernel)
    (associatedSphereKernelParameterBlockIdentitiesProof
      s g sums coordinates kernel) rfl)

/-- The comparison after using both signed block identities. -/
def associatedSphereKernelParameterBlockIdentities :
    PLift (associatedSphereKernelParameterBlockIdentitiesStage
      s g sums coordinates kernel).statement :=
  ⟨(associatedSphereKernelParameterBlockIdentitiesStage
    s g sums coordinates kernel).down⟩

end KernelParameter

end AtiyahSinger
