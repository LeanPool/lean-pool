/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelHorizontalTargetEstimates

import all LeanPool.AtiyahSinger.Analysis.AssociatedSphereKernelHorizontalTargetEstimates

/-!
# Horizontal paired limits on the target summand

The selected horizontal cutoff families satisfy both Sobolev error bounds and
converge with their literal metric adjoints on the prescribed native models.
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
local notation "nativeU₁" => associatedSphereHorizontalFamily₁ s g
local notation "Nplus" => sums.nativePlus
local notation "Nminus" => sums.nativeMinus

local notation "epsSeq" => associatedSphereCutoffSequence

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

-- Use the same canonical instance declarations as the estimate module.
attribute [local instance]
  kernelPairedLimitsSphereMeasureSmoothHorizontalTarget
  kernelPairedLimitsSphereMeasureFiniteHorizontalTarget
  associatedSphereKernelPairedLimitsBaseSourceTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsBaseTargetTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsSphereSourceTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsSphereTargetTopologyHorizontalTarget
  kernelPairedLimitsBaseSourceFiniteRankHorizontalTarget
  kernelPairedLimitsBaseTargetFiniteRankHorizontalTarget
  kernelPairedLimitsSphereSourceFiniteRankHorizontalTarget
  kernelPairedLimitsSphereTargetFiniteRankHorizontalTarget
  kernelPairedLimitsBaseSourceFiniteDimensionalHorizontalTarget
  kernelPairedLimitsBaseTargetFiniteDimensionalHorizontalTarget
  kernelPairedLimitsSphereSourceFiniteDimensionalHorizontalTarget
  kernelPairedLimitsSphereTargetFiniteDimensionalHorizontalTarget
  associatedSphereKernelPairedLimitsSourceSourceCornerTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsTargetSourceCornerTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsSourceTargetCornerTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsTargetTargetCornerTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsNativeSourceSourceTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsNativeTargetSourceTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsNativeSourceTargetTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsNativeTargetTargetTopologyHorizontalTarget
  kernelPairedLimitsPulledBackBaseSourceFiniteDimensionalHorizontalTarget
  kernelPairedLimitsPulledBackBaseTargetFiniteDimensionalHorizontalTarget
  kernelPairedLimitsAssociatedSourceFiniteRankHorizontalTarget
  kernelPairedLimitsAssociatedTargetFiniteRankHorizontalTarget
  kernelPairedLimitsAssociatedSourceFiniteDimensionalHorizontalTarget
  kernelPairedLimitsAssociatedTargetFiniteDimensionalHorizontalTarget
  associatedSphereKernelPairedLimitsNativeEvenTopologyHorizontalTarget
  associatedSphereKernelPairedLimitsNativeOddTopologyHorizontalTarget

private def associatedSphereKernelHorizontalMapComparison₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRH₁a : associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a) :=
  PLift.up ((associatedSphereKernelHorizontalLimitCompletion₁ s g sums
    Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁) (associatedSphereKernelHorizontalNativeAdjoint₁ s g)
    (associatedSphereKernelHorizontalResidualSmooth₁ s g)
    (associatedSphereKernelHorizontalRealizationSmooth₁ s g) hRH₁a)

private def associatedSphereKernelHorizontalBoundComparison₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRH₁a : associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a) :=
  PLift.up ((associatedSphereKernelHorizontalMapComparison₁ s g sums
    Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a).down (associatedSphereKernelHorizontalPositiveBound₁ s g)
    (associatedSphereKernelHorizontalNegativeBound₁ s g)
    (associatedSphereKernelHorizontalPositiveBoundNonneg₁ s g)
    (associatedSphereKernelHorizontalNegativeBoundNonneg₁ s g) (ι := ℕ))

private def associatedSphereKernelHorizontalSequenceComparison₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRH₁a : associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a) :=
  PLift.up ((associatedSphereKernelHorizontalBoundComparison₁ s g sums
    Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a).down atTop (fun m ↦ (epsSeq m).val)
    (fun m ↦ (epsSeq m).property.1.le) associatedSphereCutoffSequence_tendsto)

private def associatedSphereKernelHorizontalFamilyComparison₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRH₁a : associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a) :=
  PLift.up ((associatedSphereKernelHorizontalSequenceComparison₁ s g sums
    Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a).down (fun m ↦ nativeU₁ (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalAtlasFamily₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalAtlasFamilySmooth₁ s g (epsSeq m)))

private def associatedSphereKernelHorizontalRawLimit₁
    (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
    (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
    (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g)
    (hΘ₀₁ : associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁)
    (hΘ₁₁ : associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁)
    (hRH₁a : associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a) :=
  PLift.up ((associatedSphereKernelHorizontalFamilyComparison₁ s g sums
    Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a).down
    (fun m ↦ associatedSphereKernelHorizontalPositiveEstimate₁ s g (epsSeq m))
    (fun m ↦ associatedSphereKernelHorizontalNegativeEstimate₁ s g (epsSeq m)))

include sums in
/-- The native horizontal corner approximation and its adjoint have the prescribed limits. -/
theorem associatedSphereKernelHorizontalLimit₁ : sphereContext%[
    ∀ (Θ₀₁ : AssociatedSphereKernelZero₀₁Type s g)
      (Θ₁₁ : AssociatedSphereKernelZero₁₁Type s g)
      (RH₁a : AssociatedSphereKernelHorizontalAdjoint₁Type s g),
      associatedSphereKernelZeroSmooth₀₁ s g Θ₀₁ →
      associatedSphereKernelZeroSmooth₁₁ s g Θ₁₁ →
      associatedSphereKernelHorizontalAdjointSmooth₁ s g RH₁a →
      associatedSphereKernelHorizontalPaired₁ s g Θ₀₁ Θ₁₁ RH₁a] :=
  sphereContext%[by
    intro Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a
    delta associatedSphereKernelHorizontalPaired₁
      associatedSphereKernelHorizontalCompletion₁ associatedSphereKernelHorizontalApproximation₁
      HasNativeCornerPairedLimits
    exact (associatedSphereKernelHorizontalRawLimit₁ s g sums
      Θ₀₁ Θ₁₁ RH₁a hΘ₀₁ hΘ₁₁ hRH₁a).down]

end KernelWitnessTypes

end AtiyahSinger
